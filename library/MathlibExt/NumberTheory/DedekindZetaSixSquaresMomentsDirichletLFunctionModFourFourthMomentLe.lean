/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import MathlibExt.Analysis.SpecialFunctions.Gamma.ReciprocalStripBound
import MathlibExt.NumberTheory.DirichletPolynomial.DivisorMoments
import MathlibExt.NumberTheory.DirichletPolynomial.MeanSquare

/-!
# Fourth moment of the Dirichlet L-function modulo four

`MetaMathlibExt.dirichletLFunction_mod_four_fourth_moment_le` bounds the fourth moment
on the critical line by `C * T ^ (1 + ε)` for every nontrivial character modulo four,
`ε > 0` and `T ≥ 1`.

On each dyadic interval we subtract two Dirichlet polynomials from the square of the
L-function, one reflected by the functional equation. We bound the mean square of the
weighted remainder on the lines of real part `-1/2` and `3/2`. Hadamard's three-lines
theorem transfers these bounds to the critical line. Summing the dyadic estimates gives
the result.

Source: Naveen K. Godara and Prashant Tiwari, *The Higher Power Moments of the Coefficients of the
Dedekind Zeta Function over a Polynomial in Six Variables*, INTEGERS 25 (2025), Article A101,
Lemma 5, third display.
-/

namespace MetaMathlibExt

open Complex Filter Finset MeasureTheory Set
open scoped ComplexConjugate Topology

noncomputable section

private lemma odd_of_ne_one {χ : DirichletCharacter ℂ 4} (hχ : χ ≠ 1) : χ.Odd := by
  have hcases : ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = -1 := by decide
  have hnonunit : ¬ IsUnit (2 : ZMod 4) := by decide
  have hneg : χ (-1) ≠ 1 := by
    intro h
    apply hχ
    apply MulChar.ext'
    intro x
    rcases hcases x with rfl | rfl | rfl | rfl
    · have h0 : ¬ IsUnit (0 : ZMod 4) := by decide
      rw [χ.map_nonunit h0, (1 : DirichletCharacter ℂ 4).map_nonunit h0]
    · exact (map_one χ).trans (map_one (1 : DirichletCharacter ℂ 4)).symm
    · rw [χ.map_nonunit hnonunit, (1 : DirichletCharacter ℂ 4).map_nonunit hnonunit]
    · rwa [MulChar.one_apply isUnit_neg_one]
  have hs : χ (-1) * χ (-1) = 1 := by rw [← map_mul, neg_one_mul, neg_neg, map_one]
  change χ (-1) = -1
  exact (mul_self_eq_one_iff.mp hs).resolve_left hneg

private lemma primitive_of_ne_one {χ : DirichletCharacter ℂ 4} (hχ : χ ≠ 1) :
    χ.IsPrimitive := by
  change χ.conductor = 4
  have hd := χ.conductor_dvd_level
  have h4 : χ.conductor = 1 ∨ χ.conductor = 2 ∨ χ.conductor = 4 := by
    have hle : χ.conductor ≤ 4 := Nat.le_of_dvd (by decide) hd
    interval_cases χ.conductor <;> simp_all
  have small (n : ℕ) (hn : n = 1 ∨ n = 2) (ψ : DirichletCharacter ℂ n) : ψ = 1 := by
    rcases hn with rfl | rfl
    · exact Subsingleton.elim _ _
    · have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      apply MulChar.ext'
      intro x
      rcases hcases x with rfl | rfl
      · have h0 : ¬ IsUnit (0 : ZMod 2) := by decide
        rw [ψ.map_nonunit h0, (1 : DirichletCharacter ℂ 2).map_nonunit h0]
      · exact (map_one ψ).trans (map_one (1 : DirichletCharacter ℂ 2)).symm
  rcases h4 with h | h | h
  · exact (hχ (by simpa [small _ (.inl h) χ.primitiveCharacter]
      using χ.changeLevel_primitiveCharacter.symm)).elim
  · exact (hχ (by simpa [small _ (.inr h) χ.primitiveCharacter]
      using χ.changeLevel_primitiveCharacter.symm)).elim
  · exact h

private def line (σ t : ℝ) : ℂ := σ + t * I

private lemma line_re (σ t : ℝ) : (line σ t).re = σ := by simp [line]

private lemma line_im (σ t : ℝ) : (line σ t).im = t := by simp [line]

private lemma reflect_line (σ t : ℝ) : 1 - line σ t = line (1 - σ) (-t) := by
  apply Complex.ext <;> simp [line]

private def openStrip : Set ℂ := {z | -1 < z.re ∧ z.re < 2}

private lemma isOpen_openStrip : IsOpen openStrip :=
  (isOpen_Ioo (a := (-1 : ℝ)) (b := 2)).preimage continuous_re

private lemma analytic_interval_product {F g : ℂ → ℂ} {a b : ℝ}
    (hF : DifferentiableOn ℂ F openStrip) (hg : DifferentiableOn ℂ g openStrip)
    {z : ℂ} (hz : z ∈ openStrip) :
    DifferentiableAt ℂ (fun w => ∫ t in a..b, F (w + t * I) * conj (g (line (1 / 2) t))) z := by
  let A (w : ℂ) (t : ℝ) := w + (t : ℂ) * I
  let G (t : ℝ) := conj (g (line (1 / 2) t))
  have hG : Continuous G := by
    have hc : Continuous (line (1 / 2)) := by unfold line; fun_prop
    exact continuous_conj.comp (hg.continuousOn.comp_continuous hc (fun t => by
      change -1 < (line (1 / 2) t).re ∧ (line (1 / 2) t).re < 2
      rw [line_re]
      norm_num))
  have hA (w : ℂ) (hw : w ∈ openStrip) (t : ℝ) : A w t ∈ openStrip := by
    simpa [A, openStrip] using hw
  have hcont (w : ℂ) (hw : w ∈ openStrip) : Continuous (fun t => F (A w t) * G t) :=
    (hF.continuousOn.comp_continuous (by dsimp [A]; fun_prop) (hA w hw)).mul hG
  have hder : ContinuousOn (deriv F) openStrip :=
    (hF.contDiffOn (n := 1) isOpen_openStrip).continuousOn_deriv_of_isOpen isOpen_openStrip le_rfl
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_openStrip z hz
  have hpos : 0 < r / 2 := by positivity
  have hsmall : Metric.closedBall z (r / 2) ⊆ openStrip := fun w hw =>
    hball (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hw).trans_lt (by linarith)))
  let K := Metric.closedBall z (r / 2) ×ˢ Set.uIcc a b
  have hK : IsCompact K := (isCompact_closedBall (x := z) (r := r / 2)).prod isCompact_uIcc
  let D (w : ℂ) (t : ℝ) := deriv F (A w t) * G t
  have hD : ContinuousOn (Function.uncurry D) K := by
    apply ContinuousOn.mul
    · have hc : Continuous (Function.uncurry A) := by
        dsimp [Function.uncurry, A]
        fun_prop
      exact hder.comp hc.continuousOn (fun p hp => hA p.1 (hsmall hp.1) p.2)
    · exact (hG.comp continuous_snd).continuousOn
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hD
  have hmeas : Continuous (D z) :=
    (hder.comp_continuous (by dsimp [A]; fun_prop) (hA z hz)).mul hG
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.closedBall_mem_nhds z hpos)
    (Filter.eventually_of_mem (isOpen_openStrip.mem_nhds hz)
      (fun w hw => (hcont w hw).aestronglyMeasurable))
    ((hcont z hz).intervalIntegrable _ _) hmeas.aestronglyMeasurable
    (bound := fun _ => C) ?_ intervalIntegrable_const ?_).2.differentiableAt
  · exact Filter.Eventually.of_forall fun t ht w hw => hC (w, t) ⟨hw, uIoc_subset_uIcc ht⟩
  · refine Filter.Eventually.of_forall fun t _ w hw => ?_
    have hd := (hF.differentiableAt (isOpen_openStrip.mem_nhds (hA w (hsmall hw) t))).hasDerivAt
    simpa [A, D, Function.comp_def] using (hd.comp w ((hasDerivAt_id w).add_const
      ((t : ℂ) * I))).mul_const (G t)

-- Pair each translate of F with its values on the critical line. The resulting analytic
-- function equals the desired integral M at the center and has norm at most (B + M) / 2
-- on both edges. Three-lines then gives M ≤ (B + M) / 2.
private lemma integral_norm_sq_middle {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F openStrip)
    {a b B : ℝ} (hab : a ≤ b)
    (hbounded : ∃ C : ℝ, ∀ z : ℂ, -(1 / 2) ≤ z.re → z.re ≤ 3 / 2 → ‖F z‖ ≤ C)
    (hboundary : ∀ σ : ℝ, (σ = -(1 / 2) ∨ σ = 3 / 2) →
      ∀ v : ℝ, (∫ t in (a + v)..(b + v), ‖F (line σ t)‖ ^ 2) ≤ B) :
    (∫ t in a..b, ‖F (line (1 / 2) t)‖ ^ 2) ≤ B := by
  let c : ℂ := 1 / 2
  let H (z : ℂ) := ∫ t in a..b, F (z + t * I) * conj (F (line (1 / 2) t))
  let M := ∫ t in a..b, ‖F (line (1 / 2) t)‖ ^ 2
  let strip := HadamardThreeLines.verticalClosedStrip (-(1 / 2)) (3 / 2)
  have hstrip : ∀ z ∈ strip, z ∈ openStrip := by
    intro z hz
    change -(1 / 2) ≤ z.re ∧ z.re ≤ 3 / 2 at hz
    change -1 < z.re ∧ z.re < 2
    constructor <;> linarith [hz.1, hz.2]
  have hHd : DifferentiableOn ℂ H strip := fun z hz =>
    (analytic_interval_product hF hF (a := a) (b := b) (hstrip z hz)).differentiableWithinAt
  have hH : DiffContOnCl ℂ H (HadamardThreeLines.verticalStrip (-(1 / 2)) (3 / 2)) := by
    apply DifferentiableOn.diffContOnCl
    have he : closure (HadamardThreeLines.verticalStrip (-(1 / 2)) (3 / 2)) = strip := by
      unfold HadamardThreeLines.verticalStrip strip HadamardThreeLines.verticalClosedStrip
      rw [closure_preimage_re, closure_Ioo (by norm_num : (-(1 / 2) : ℝ) ≠ 3 / 2)]
    rwa [he]
  have hcenter : c ∈ strip := by change -(1 / 2) ≤ c.re ∧ c.re ≤ 3 / 2; norm_num [c]
  have hcont (z : ℂ) (hz : z ∈ openStrip) : Continuous (fun t : ℝ => F (z + t * I)) :=
    hF.continuousOn.comp_continuous (by fun_prop) (fun t => by simpa [openStrip] using hz)
  have hcontc : Continuous (fun t => F (line (1 / 2) t)) := by
    simpa [line, c] using hcont c (hstrip c hcenter)
  have hM : 0 ≤ M := intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _)
  have hMc : ‖H c‖ = M := by
    have he : H c = (M : ℂ) := by
      dsimp only [H, M]
      rw [← intervalIntegral.integral_ofReal]
      exact intervalIntegral.integral_congr (fun t _ => by
        simp only [c, line, ofReal_div, ofReal_one, ofReal_ofNat, mul_conj, normSq_eq_norm_sq])
    rw [he, Complex.norm_real, Real.norm_of_nonneg hM]
  obtain ⟨C, hC⟩ := hbounded
  have hCb : BddAbove ((norm ∘ H) '' strip) := by
    refine ⟨C * C * (b - a), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    change -(1 / 2) ≤ z.re ∧ z.re ≤ 3 / 2 at hz
    change ‖H z‖ ≤ _
    unfold H
    rw [← abs_of_nonneg (sub_nonneg.mpr hab)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t _
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul (hC _ (by simpa using hz.1) (by simpa using hz.2))
      (hC _ (by rw [line_re]; norm_num) (by rw [line_re]; norm_num))
      (norm_nonneg _) ((norm_nonneg _).trans (hC c (by norm_num [c]) (by norm_num [c])))
  have hB0 : 0 ≤ B := (intervalIntegral.integral_nonneg
    (a := a + 0) (b := b + 0) (by linarith)
    (f := fun t => ‖F (line (-(1 / 2)) t)‖ ^ 2) fun _ _ => sq_nonneg _).trans
      (hboundary _ (.inl rfl) 0)
  have hside (z : ℂ) (hz : z.re = -(1 / 2) ∨ z.re = 3 / 2) : ‖H z‖ ≤ (B + M) / 2 := by
    have hz' : z ∈ openStrip := by
      change -1 < z.re ∧ z.re < 2
      rcases hz with h | h <;> rw [h] <;> norm_num
    have he (t : ℝ) : z + (t : ℂ) * I = line z.re (t + z.im) := by
      apply Complex.ext <;> simp [line, add_comm]
    have hs : (∫ t in a..b, ‖F (z + t * I)‖ ^ 2) ≤ B := by
      simp_rw [he]
      rw [intervalIntegral.integral_comp_add_right (fun t => ‖F (line z.re t)‖ ^ 2)]
      exact hboundary _ hz _
    have h1 : IntervalIntegrable (fun t : ℝ => ‖F (z + t * I)‖ ^ 2) volume a b :=
      ((hcont z hz').norm.pow 2).intervalIntegrable a b
    have h2 : IntervalIntegrable (fun t => ‖F (line (1 / 2) t)‖ ^ 2) volume a b :=
      (hcontc.norm.pow 2).intervalIntegrable a b
    calc
      ‖H z‖ ≤ ∫ t in a..b, ‖F (z + t * I) * conj (F (line (1 / 2) t))‖ :=
        intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ t in a..b, (‖F (z + t * I)‖ ^ 2 + ‖F (line (1 / 2) t)‖ ^ 2) / 2 := by
        apply intervalIntegral.integral_mono_on hab
          (((hcont z hz').mul (continuous_conj.comp hcontc)).norm.intervalIntegrable _ _)
          ((h1.add h2).div_const _)
        intro t _
        change ‖F (z + t * I) * conj (F (line (1 / 2) t))‖ ≤
          (‖F (z + t * I)‖ ^ 2 + ‖F (line (1 / 2) t)‖ ^ 2) / 2
        rw [norm_mul, RCLike.norm_conj]
        nlinarith [sq_nonneg (‖F (z + t * I)‖ - ‖F (line (1 / 2) t)‖)]
      _ ≤ (B + M) / 2 := by
        rw [intervalIntegral.integral_div, intervalIntegral.integral_add h1 h2]
        linarith
  by_cases hzero : (B + M) / 2 = 0
  · linarith
  have hm := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (by norm_num : (-(1 / 2) : ℝ) < 3 / 2) hcenter hH hCb
    (fun z hz => hside z (.inl (Set.mem_singleton_iff.mp hz)))
    (fun z hz => hside z (.inr (Set.mem_singleton_iff.mp hz)))
  norm_num [c] at hm
  rw [← Real.rpow_add (lt_of_le_of_ne (by positivity) (Ne.symm hzero))] at hm
  norm_num [hMc] at hm
  linarith

private def coefficient (χ : DirichletCharacter ℂ 4) : ℕ → ℂ :=
  LSeries.convolution (fun n => χ n) (fun n => χ n)

private lemma norm_coefficient_le (χ : DirichletCharacter ℂ 4) (n : ℕ) :
    ‖coefficient χ n‖ ≤ n.divisors.card := by
  simp only [coefficient, LSeries.convolution_def]
  calc
    _ ≤ ∑ p ∈ n.divisorsAntidiagonal, ‖χ (p.1 : ZMod 4) * χ (p.2 : ZMod 4)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _p ∈ n.divisorsAntidiagonal, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro p _
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (χ.norm_le_one _) (norm_nonneg _)).trans
        (by simpa using χ.norm_le_one (p.1 : ZMod 4))
    _ = _ := by
      rw [Nat.sum_divisorsAntidiagonal (fun _ _ => (1 : ℝ))]
      simp

private lemma hasSum_coefficient (χ : DirichletCharacter ℂ 4) {s : ℂ} (hs : 1 < s.re) :
    HasSum (LSeries.term (coefficient χ) s) (χ.LFunction s ^ 2) := by
  have h := (χ.LSeriesSummable_of_one_lt_re hs).LSeriesHasSum
  rw [← χ.LFunction_eq_LSeries hs] at h
  have hh := h.convolution h
  change HasSum (LSeries.term (coefficient χ) s) (_ * _) at hh
  rwa [pow_two]

private def polynomial (l N : ℕ) (d : ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Ioc l N, d n * Complex.exp (-(Real.log n : ℂ) * s)

private lemma differentiable_polynomial (l N : ℕ) (d : ℕ → ℂ) :
    Differentiable ℂ (polynomial l N d) := by
  unfold polynomial
  fun_prop

private lemma polynomial_eq_value (l N : ℕ) (d : ℕ → ℂ) (σ t : ℝ) :
    polynomial l N d (line σ t) = DirichletPolynomial.value N
      (fun n => if l < n then d n * ((n : ℝ) ^ (-σ) : ℝ) else 0) t := by
  unfold polynomial DirichletPolynomial.value
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hset : (Finset.Icc 1 N).filter (l < ·) = Finset.Ioc l N := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hset]
  apply Finset.sum_congr rfl
  intro n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt (mem_Ioc.mp hn).1)
  rw [Real.rpow_def_of_pos hnpos, Complex.ofReal_exp, line]
  push_cast
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  ring

private lemma polynomial_moment {d : ℕ → ℂ} (hd : ∀ n, ‖d n‖ ≤ n.divisors.card)
    {l N : ℕ} {σ A : ℝ} (hA : 0 ≤ A)
    (hweight : ∀ n ∈ Finset.Ioc l N, (n : ℝ) ^ (1 - 2 * σ) ≤ A)
    {a b : ℝ} (hab : a ≤ b) (hlen : b - a ≤ N) :
    (∫ t in a..b, ‖polynomial l N d (line σ t)‖ ^ 2) ≤
      5 * N * A * (1 + Real.log N) ^ 5 := by
  let c (n : ℕ) := if l < n then d n * ((n : ℝ) ^ (-σ) : ℝ) else 0
  have hc (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
      ‖c n‖ ^ 2 ≤ A * ((n.divisors.card : ℝ) ^ 2 / (n : ℝ)) := by
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (mem_Icc.mp hn).1
    by_cases hl : l < n
    · simp only [c, ite_eq_left hl, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos hnpos _), mul_pow]
      have he : ((n : ℝ) ^ (-σ)) ^ 2 = (n : ℝ) ^ (1 - 2 * σ) / n := by
        calc
          _ = (n : ℝ) ^ (-σ + -σ) := by rw [sq, Real.rpow_add hnpos]
          _ = (n : ℝ) ^ ((1 - 2 * σ) - 1) := by congr 1; ring
          _ = _ := by rw [Real.rpow_sub hnpos, Real.rpow_one]
      rw [he]
      calc
        _ ≤ (n.divisors.card : ℝ) ^ 2 * ((n : ℝ) ^ (1 - 2 * σ) / n) := by gcongr; exact hd n
        _ ≤ _ := by
          rw [← mul_div_assoc, ← mul_div_assoc, mul_comm A]
          gcongr
          exact hweight n (Finset.mem_Ioc.mpr ⟨hl, (mem_Icc.mp hn).2⟩)
    · simp only [c, ite_eq_right hl, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      positivity
  have hsum : ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 ≤ A * (1 + Real.log N) ^ 4 := by
    calc
      _ ≤ ∑ n ∈ Icc 1 N, A * ((n.divisors.card : ℝ) ^ 2 / (n : ℝ)) :=
        Finset.sum_le_sum hc
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (by
          simpa using DirichletPolynomial.sum_divisor_pow_div_le 2 N) hA
  have hlog : 0 ≤ Real.log (N : ℝ) := by
    cases N with
    | zero => simp
    | succ n => exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos n)
  have hmajor : b - a + 4 * N * (1 + Real.log N) ≤ 5 * N * (1 + Real.log N) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hlog]
  simp_rw [polynomial_eq_value]
  calc
    _ ≤ (b - a + 4 * N * (1 + Real.log N)) * ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 :=
      DirichletPolynomial.integral_norm_sq_le _ _ hab
    _ ≤ (5 * N * (1 + Real.log N)) * (A * (1 + Real.log N) ^ 4) := by
      gcongr
    _ = _ := by ring

private lemma log_power_le {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : 1 ≤ x) :
    (1 + Real.log x) ^ 5 ≤ (1 + 5 / δ) ^ 5 * x ^ δ := by
  have hx0 : 0 ≤ x := by positivity
  have hp : 1 ≤ x ^ (δ / 5) := Real.one_le_rpow hx (by positivity)
  have hl := Real.log_le_rpow_div hx0 (show 0 < δ / 5 by positivity)
  have hm : 1 + Real.log x ≤ (1 + 5 / δ) * x ^ (δ / 5) := by
    rw [div_div_eq_mul_div] at hl
    calc
      _ ≤ 1 + x ^ (δ / 5) * 5 / δ := add_le_add_right hl 1
      _ ≤ _ := by
        calc
          _ ≤ x ^ (δ / 5) + x ^ (δ / 5) * 5 / δ := add_le_add_left hp _
          _ = _ := by ring
  calc
    _ ≤ ((1 + 5 / δ) * x ^ (δ / 5)) ^ 5 :=
      pow_le_pow_left₀ (by linarith [Real.log_nonneg hx]) hm 5
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hx0]
      congr 2
      norm_num

private lemma term_eq (d : ℕ → ℂ) (s : ℂ) {n : ℕ} (hn : 0 < n) :
    LSeries.term d s n = d n * Complex.exp (-(Real.log n : ℂ) * s) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [LSeries.term_of_ne_zero hn.ne', div_eq_mul_inv, ← Complex.cpow_neg,
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne'), ← Complex.ofReal_natCast,
    ← Complex.ofReal_log hn'.le]
  congr 2
  ring

private lemma polynomial_concat (d : ℕ → ℂ) (s : ℂ) {l m n : ℕ}
    (hlm : l ≤ m) (hmn : m ≤ n) :
    polynomial l n d s = polynomial l m d s + polynomial m n d s := by
  exact (Finset.sum_Ioc_consecutive _ hlm hmn).symm

-- On the line of absolute convergence the j-th dyadic block has L² norm bounded by
-- a constant times N^((δ - 1) / 2) * r^j. Since δ < 1 the geometric series converges.
private lemma tail_moment {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (χ : DirichletCharacter ℂ 4) (N : ℕ), 0 < N →
      ∀ a b : ℝ, a ≤ b → b - a ≤ N →
        (∫ t in a..b, ‖χ.LFunction (line (3 / 2) t) ^ 2 -
          polynomial 0 N (coefficient χ) (line (3 / 2) t)‖ ^ 2) ≤ K * (N : ℝ) ^ (δ - 1) := by
  let r : ℝ := 2 ^ ((δ - 1) / 2)
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r < 1 := by
    change (2 : ℝ) ^ ((δ - 1) / 2) < 1
    rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  let A : ℝ := 10 * (1 + 5 / δ) ^ 5 * (2 : ℝ) ^ δ
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hgeom : ∀ k : ℕ, ∑ j ∈ range k, r ^ j ≤ (1 - r)⁻¹ := by
    intro k
    have hsum := (hasSum_geometric_of_lt_one hr.le hr1).summable
    exact (hsum.sum_le_tsum _ (fun j _ => pow_nonneg hr.le j)).trans_eq
      (tsum_geometric_of_lt_one hr.le hr1)
  refine ⟨A * ((1 - r)⁻¹) ^ 2, by positivity, ?_⟩
  intro χ N hN a b hab hlen
  let d := coefficient χ
  let M (k : ℕ) := N * 2 ^ k
  let P (j : ℕ) (t : ℝ) := polynomial (M j) (M (j + 1)) d (line (3 / 2) t)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hMpos (j : ℕ) : 0 < (M j : ℝ) := by dsimp [M]; positivity
  have hM (j : ℕ) : N ≤ M j :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have hM2 (j : ℕ) : M (j + 1) = 2 * M j := by dsimp [M]; rw [pow_succ]; ring
  have hblock (j : ℕ) :
      (∫ t in a..b, ‖P j t‖ ^ 2) ≤ A * (N : ℝ) ^ (δ - 1) * (r ^ j) ^ 2 := by
    have hlen' : b - a ≤ (2 * M j : ℕ) := hlen.trans (by exact_mod_cast (show N ≤ 2 * M j by
      have := hM j
      omega))
    simp only [P, hM2]
    have hp := polynomial_moment (norm_coefficient_le χ) (l := M j) (σ := 3 / 2)
      (A := (M j : ℝ) ^ (-2 : ℝ)) (by positivity) (by
        intro n hn
        rw [show (1 - 2 * (3 / 2) : ℝ) = -2 by norm_num]
        exact Real.rpow_le_rpow_of_nonpos (hMpos j)
          (by exact_mod_cast (mem_Ioc.mp hn).1.le) (by norm_num)) hab hlen'
    have hlog := log_power_le hδ (x := ((2 * M j : ℕ) : ℝ)) (by
      exact_mod_cast (show 1 ≤ 2 * M j by have := hM j; omega))
    refine hp.trans ((mul_le_mul_of_nonneg_left hlog (by positivity)).trans_eq ?_)
    push_cast
    rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) (hMpos j).le]
    have hrj : (r ^ j) ^ 2 = (2 ^ j : ℝ) ^ (δ - 1) := by
      dsimp [r]
      rw [← pow_mul, ← Real.rpow_mul_natCast (by norm_num : 0 ≤ (2 : ℝ)),
        ← Real.rpow_natCast_mul (by norm_num : 0 ≤ (2 : ℝ))]
      congr 1
      push_cast
      ring
    rw [hrj, mul_assoc A, ← Real.mul_rpow hN'.le (by positivity)]
    have hNM : (N : ℝ) * 2 ^ j = M j := by simp [M]
    rw [hNM]
    have hpow : (M j : ℝ) * (M j : ℝ) ^ (-2 : ℝ) * (M j : ℝ) ^ δ =
        (M j : ℝ) ^ (δ - 1) := by
      nth_rw 1 [← Real.rpow_one (M j : ℝ)]
      rw [← Real.rpow_add (hMpos j), ← Real.rpow_add (hMpos j)]
      congr 1
      ring
    dsimp [A]
    linear_combination (10 * (1 + 5 / δ) ^ 5 * (2 : ℝ) ^ δ) * hpow
  let S (k : ℕ) (t : ℝ) := ∑ j ∈ range k, P j t
  have htel (k : ℕ) (t : ℝ) :
      polynomial 0 (M k) d (line (3 / 2) t) -
        polynomial 0 N d (line (3 / 2) t) = S k t := by
    induction k with
    | zero => simp [M, S]
    | succ k ih =>
      rw [polynomial_concat d _ (Nat.zero_le (M k)) (by rw [hM2]; omega)]
      dsimp only [S]
      rw [sum_range_succ]
      change _ = S k t + P k t
      rw [← ih, add_sub_right_comm]
  have hScont (k : ℕ) : Continuous (S k) := by
    apply continuous_finsetSum
    intro j _
    exact (differentiable_polynomial _ _ _).continuous.comp (by unfold line; fun_prop)
  -- Use Cauchy-Schwarz with weights r^j before passing to the limit in the integral.
  have hS (k : ℕ) :
      (∫ t in a..b, ‖S k t‖ ^ 2) ≤ A * (N : ℝ) ^ (δ - 1) * ((1 - r)⁻¹) ^ 2 := by
    have hm (t : ℝ) : ‖S k t‖ ^ 2 ≤ (∑ j ∈ range k, r ^ j) *
        ∑ j ∈ range k, ((r ^ j)⁻¹ * ‖P j t‖ ^ 2) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (range k)
        (fun j => √(r ^ j)) (fun j => ‖P j t‖ / √(r ^ j))
      have hf (j : ℕ) : 0 < √(r ^ j) := Real.sqrt_pos.2 (pow_pos hr _)
      have h₁ (j : ℕ) : √(r ^ j) * (‖P j t‖ / √(r ^ j)) = ‖P j t‖ := by
        field_simp
      have h₂ (j : ℕ) : (‖P j t‖ / √(r ^ j)) ^ 2 = (r ^ j)⁻¹ * ‖P j t‖ ^ 2 := by
        rw [div_pow, Real.sq_sqrt (pow_nonneg hr.le _), div_eq_inv_mul]
      simp_rw [h₁, h₂, Real.sq_sqrt (pow_nonneg hr.le _)] at h
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans h
    have hPcont (j : ℕ) : Continuous (fun t => (r ^ j)⁻¹ * ‖P j t‖ ^ 2) :=
      continuous_const.mul (((differentiable_polynomial _ _ _).continuous.comp
        (by unfold line; fun_prop)).norm.pow 2)
    calc
      _ ≤ ∫ t in a..b, (∑ j ∈ range k, r ^ j) *
          ∑ j ∈ range k, (r ^ j)⁻¹ * ‖P j t‖ ^ 2 :=
        intervalIntegral.integral_mono_on hab ((hScont k).norm.pow 2 |>.intervalIntegrable _ _)
          ((continuous_finsetSum _ (fun j _ => hPcont j)).const_mul _ |>.intervalIntegrable _ _)
          (fun t _ => hm t)
      _ = (∑ j ∈ range k, r ^ j) *
          ∑ j ∈ range k, (r ^ j)⁻¹ * ∫ t in a..b, ‖P j t‖ ^ 2 := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_finsetSum (fun j _ => (hPcont j).intervalIntegrable _ _)]
        simp_rw [intervalIntegral.integral_const_mul]
      _ ≤ (∑ j ∈ range k, r ^ j) *
          ∑ j ∈ range k, (r ^ j)⁻¹ * (A * (N : ℝ) ^ (δ - 1) * (r ^ j) ^ 2) := by
        gcongr with j _
        exact hblock j
      _ = A * (N : ℝ) ^ (δ - 1) * (∑ j ∈ range k, r ^ j) ^ 2 := by
        have hcancel (j : ℕ) :
            (r ^ j)⁻¹ * (A * (N : ℝ) ^ (δ - 1) * (r ^ j) ^ 2) =
              (A * (N : ℝ) ^ (δ - 1)) * r ^ j := by
          have := (pow_pos hr j).ne'
          field_simp
        simp_rw [hcancel, ← Finset.mul_sum]
        ring
      _ ≤ _ := by gcongr; exact hgeom k
  have hpartial (m : ℕ) (t : ℝ) :
      polynomial 0 m d (line (3 / 2) t) =
        ∑ n ∈ range (m + 1), LSeries.term d (line (3 / 2) t) n := by
    rw [Finset.sum_range_succ']
    rw [LSeries.term_zero, add_zero]
    unfold polynomial
    apply Finset.sum_nbij (fun n => n - 1)
    · intro n hn
      simp only [Finset.mem_Ioc, Finset.mem_range] at hn ⊢
      omega
    · intro n hn m hm he
      have hn' := Finset.mem_Ioc.mp (Finset.mem_coe.mp hn)
      have hm' := Finset.mem_Ioc.mp (Finset.mem_coe.mp hm)
      change n - 1 = m - 1 at he
      omega
    · intro n hn
      refine ⟨n + 1, Finset.mem_coe.mpr (Finset.mem_Ioc.mpr ⟨by omega, ?_⟩), by simp⟩
      have hn' := Finset.mem_range.mp (Finset.mem_coe.mp hn)
      omega
    · intro n hn
      rw [Nat.sub_add_cancel (mem_Ioc.mp hn).1, term_eq _ _ (mem_Ioc.mp hn).1]
  have hlim (t : ℝ) : Tendsto (fun k => S k t) atTop
      (𝓝 (χ.LFunction (line (3 / 2) t) ^ 2 - polynomial 0 N d (line (3 / 2) t))) := by
    have hsum := HasSum.tendsto_sum_nat
      (hasSum_coefficient χ (s := line (3 / 2) t) (by rw [line_re]; norm_num))
    have htop : Tendsto (fun k => M k + 1) atTop atTop := by
      apply tendsto_atTop_mono (f := fun k => 2 ^ k)
      · intro k
        dsimp [M]
        exact (Nat.le_mul_of_pos_left _ hN).trans (Nat.le_succ _)
      · exact tendsto_pow_atTop_atTop_of_one_lt (by decide)
    simp_rw [← htel, hpartial]
    exact (hsum.comp htop).sub_const _
  let w (n : ℕ) := ‖LSeries.term d (3 / 2) n‖
  have hw : Summable w :=
    (hasSum_coefficient χ (s := 3 / 2) (by norm_num)).summable.norm
  have hw0 (n : ℕ) : 0 ≤ w n := norm_nonneg _
  have hwn (n : ℕ) (hn : 0 < n) (t : ℝ) :
      ‖d n * Complex.exp (-(Real.log n : ℂ) * line (3 / 2) t)‖ = w n := by
    dsimp only [w]
    rw [term_eq _ _ hn, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
    congr 2
    simp only [Complex.mul_re, line_re, line_im, ofReal_re, div_ofNat_re, neg_re, neg_im,
      ofReal_im, neg_zero, zero_mul, sub_zero]
    norm_num
  have hPnorm (l m : ℕ) (t : ℝ) : ‖polynomial l m d (line (3 / 2) t)‖ ≤ ∑' n, w n := by
    unfold polynomial
    refine (norm_sum_le _ _).trans ?_
    refine (le_of_eq (Finset.sum_congr rfl fun n hn =>
      hwn n (Nat.zero_lt_of_lt (mem_Ioc.mp hn).1) t)).trans ?_
    exact hw.sum_le_tsum _ (fun n _ => hw0 n)
  have hbound (k : ℕ) (t : ℝ) : ‖S k t‖ ^ 2 ≤ (2 * ∑' n, w n) ^ 2 := by
    rw [← htel]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    exact (norm_sub_le _ _).trans (by linarith [hPnorm 0 (M k) t, hPnorm 0 N t])
  rw [intervalIntegral.integral_of_le hab]
  have hconv := MeasureTheory.tendsto_integral_of_dominated_convergence
    (μ := volume.restrict (Set.Ioc a b)) (fun _ => (2 * ∑' n, w n) ^ 2)
    (fun k => ((hScont k).norm.pow 2).aestronglyMeasurable)
    (integrable_const _) (fun k => Filter.Eventually.of_forall fun t => by
      simpa [Real.norm_of_nonneg (sq_nonneg (‖S k t‖))] using hbound k t)
    (Filter.Eventually.of_forall fun t => (hlim t).norm.pow 2)
  refine le_of_tendsto hconv (Filter.Eventually.of_forall fun k => ?_)
  rw [← intervalIntegral.integral_of_le hab]
  exact (hS k).trans_eq (by ring)

private def arch (s : ℂ) : ℂ := (s + 1).Gammaℝ

private def reflection (χ : DirichletCharacter ℂ 4) (s : ℂ) : ℂ :=
  (4 : ℂ) ^ (1 / 2 - s) * χ.rootNumber * (arch (1 - s) / arch s)

private lemma arch_ne_zero {s : ℂ} (hs : -1 < s.re) : arch s ≠ 0 := by
  apply Complex.Gammaℝ_ne_zero_of_re_pos
  simp
  linarith

private lemma arch_differentiableAt {s : ℂ} (hs : -1 < s.re) : DifferentiableAt ℂ arch s := by
  have hpos : 0 < ((s + 1) / 2).re := by simp [div_ofNat_re]; linarith
  unfold arch
  simp only [Complex.Gammaℝ_def,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
  apply DifferentiableAt.mul (by fun_prop)
  apply DifferentiableAt.comp s _ (by fun_prop)
  apply Complex.differentiableAt_Gamma
  intro n hn
  have he := congrArg Complex.re hn
  simp only [neg_re, natCast_re] at he
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma reflection_differentiableOn (χ : DirichletCharacter ℂ 4) :
    DifferentiableOn ℂ (reflection χ) openStrip := by
  intro s hs
  change -1 < s.re ∧ s.re < 2 at hs
  apply DifferentiableAt.differentiableWithinAt
  unfold reflection
  simp only [Complex.cpow_def_of_ne_zero (by norm_num : (4 : ℂ) ≠ 0)]
  apply DifferentiableAt.mul (by fun_prop)
  apply DifferentiableAt.div
  · exact (arch_differentiableAt (by simp; linarith [hs.2])).comp s (by fun_prop)
  · exact arch_differentiableAt hs.1
  · exact arch_ne_zero hs.1

private lemma reflection_eq {χ : DirichletCharacter ℂ 4} (hχ : χ ≠ 1) {s : ℂ}
    (hs : s ∈ openStrip) : χ.LFunction s = reflection χ s * (χ⁻¹).LFunction (1 - s) := by
  change -1 < s.re ∧ s.re < 2 at hs
  have hne : χ⁻¹ ≠ 1 := by simpa using hχ
  have h1 : χ.gammaFactor s = arch s := (odd_of_ne_one hχ).gammaFactor_def s
  have h2 : (χ⁻¹).gammaFactor (1 - s) = arch (1 - s) := (odd_of_ne_one hne).gammaFactor_def (1 - s)
  have ha : arch (1 - s) ≠ 0 := arch_ne_zero (by simp; linarith [hs.2])
  have hef := (primitive_of_ne_one hχ).completedLFunction_one_sub (1 - s)
  rw [sub_sub_cancel] at hef
  rw [χ.LFunction_eq_completed_div_gammaFactor s (.inr (by decide)), h1, hef,
    DirichletCharacter.LFunction_eq_completed_div_gammaFactor _ (1 - s) (.inr (by decide)), h2]
  unfold reflection
  rw [show (1 - s - 1 / 2 : ℂ) = 1 / 2 - s by ring]
  field_simp
  ring_nf

private lemma arch_norm (σ t : ℝ) :
    ‖arch (line σ t)‖ = Real.pi ^ (-(σ + 1) / 2) * ‖Gamma (line ((σ + 1) / 2) (t / 2))‖ := by
  rw [arch, Complex.Gammaℝ_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  have harg : (line σ t + 1) / 2 = line ((σ + 1) / 2) (t / 2) := by
    apply Complex.ext <;> simp [line, div_ofNat_re, div_ofNat_im]
  rw [neg_div, neg_re, harg, line_re]
  congr 2
  ring

private lemma reflection_norm (χ : DirichletCharacter ℂ 4) (σ t : ℝ) :
    ‖reflection χ (line σ t)‖ =
      (4 : ℝ) ^ (1 / 2 - σ) * ‖χ.rootNumber‖ *
        (‖arch (line (1 - σ) (-t))‖ / ‖arch (line σ t)‖) := by
  rw [reflection, norm_mul, norm_mul, norm_div, reflect_line]
  simp only [← Complex.ofReal_ofNat (n := 4), Complex.norm_cpow_eq_rpow_re_of_pos
    (by norm_num : (0 : ℝ) < 4), sub_re, div_ofNat_re, one_re, line_re]

private lemma norm_Gamma_line_neg (σ t : ℝ) :
    ‖Gamma (line σ (-t))‖ = ‖Gamma (line σ t)‖ := by
  have he : line σ (-t) = conj (line σ t) := by apply Complex.ext <;> simp [line]
  rw [he, Complex.Gamma_conj, RCLike.norm_conj]

private lemma gamma_step_norm (t : ℝ) :
    ‖Gamma (line (5 / 4) t)‖ = ‖line (1 / 4) t‖ * ‖Gamma (line (1 / 4) t)‖ := by
  have he : line (5 / 4) t = line (1 / 4) t + 1 := by
    apply Complex.ext <;> norm_num [line_re, line_im]
  have hn : line (1 / 4) t ≠ 0 := by
    intro h
    have : (1 / 4 : ℝ) = 0 := by simpa [line_re] using congrArg Complex.re h
    norm_num at this
  rw [he, Gamma_add_one _ hn, norm_mul, mul_comm]

private lemma reflection_center (χ : DirichletCharacter ℂ 4) (t : ℝ) :
    ‖reflection χ (line (1 / 2) t)‖ = ‖χ.rootNumber‖ := by
  rw [reflection_norm, sub_self, Real.rpow_zero, one_mul]
  norm_num only [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  have he : ‖arch (line (1 / 2) (-t))‖ = ‖arch (line (1 / 2) t)‖ := by
    rw [arch_norm, arch_norm, show -t / 2 = -(t / 2) by ring, norm_Gamma_line_neg]
  rw [he, div_self (norm_ne_zero_iff.mpr (arch_ne_zero (by rw [line_re]; norm_num))), mul_one]

private lemma reflection_left (χ : DirichletCharacter ℂ 4) (t : ℝ) :
    ‖reflection χ (line (-(1 / 2)) t)‖ =
      (4 / Real.pi) * ‖χ.rootNumber‖ * ‖line (1 / 4) (t / 2)‖ := by
  rw [reflection_norm, arch_norm, arch_norm]
  norm_num only [show (1 / 2 - -(1 / 2) : ℝ) = 1 by norm_num, Real.rpow_one,
    show (-(1 - -(1 / 2) + 1) / 2 : ℝ) = -(5 / 4) by norm_num,
    show (-( -(1 / 2) + 1) / 2 : ℝ) = -(1 / 4) by norm_num,
    show ((1 - -(1 / 2) + 1) / 2 : ℝ) = 5 / 4 by norm_num,
    show ((-(1 / 2) + 1) / 2 : ℝ) = 1 / 4 by norm_num]
  rw [neg_div, norm_Gamma_line_neg, gamma_step_norm]
  have hG : ‖Gamma (line (1 / 4) (t / 2))‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (Gamma_ne_zero_of_re_pos (by rw [line_re]; norm_num))
  rw [show (-(5 / 4) : ℝ) = -(1 / 4) - 1 by norm_num,
    Real.rpow_sub Real.pi_pos, Real.rpow_one]
  field_simp

private lemma reflection_right (χ : DirichletCharacter ℂ 4) (t : ℝ) :
    ‖reflection χ (line (3 / 2) t)‖ =
      (Real.pi / 4) * ‖χ.rootNumber‖ / ‖line (1 / 4) (t / 2)‖ := by
  rw [reflection_norm, arch_norm, arch_norm]
  norm_num only [show (1 / 2 - 3 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one,
    show (-(1 - 3 / 2 + 1) / 2 : ℝ) = -(1 / 4) by norm_num,
    show (-(3 / 2 + 1) / 2 : ℝ) = -(5 / 4) by norm_num,
    show ((1 - 3 / 2 + 1) / 2 : ℝ) = 1 / 4 by norm_num,
    show ((3 / 2 + 1) / 2 : ℝ) = 5 / 4 by norm_num]
  rw [neg_div, norm_Gamma_line_neg, gamma_step_norm]
  have hG : ‖Gamma (line (1 / 4) (t / 2))‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (Gamma_ne_zero_of_re_pos (by rw [line_re]; norm_num))
  have ht : ‖line (1 / 4) (t / 2)‖ ≠ 0 := by
    have h := abs_re_le_norm (line (1 / 4) (t / 2))
    rw [line_re] at h
    norm_num at h
    exact (lt_of_lt_of_le (by norm_num) h).ne'
  rw [show (-(5 / 4) : ℝ) = -(1 / 4) - 1 by norm_num,
    Real.rpow_sub Real.pi_pos, Real.rpow_one]
  field_simp

-- The Gaussian controls growth at infinity. The quadratic factor offsets the denominator
-- in the squared reflection factor on the right edge, even when the height is small.
private def weight (X : ℝ) (s : ℂ) : ℂ :=
  (X : ℂ) ^ (s - 1 / 2) * ((s + 1) / (X : ℂ)) ^ 2 * Complex.exp ((s / (X : ℂ)) ^ 2)

private lemma differentiable_weight {X : ℝ} (hX : 0 < X) : Differentiable ℂ (weight X) := by
  unfold weight
  simp only [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hX.ne')]
  fun_prop

private lemma norm_line_sq (σ t : ℝ) : ‖line σ t‖ ^ 2 = σ ^ 2 + t ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, line_re, line_im]
  ring

private lemma weight_norm {X : ℝ} (hX : 0 < X) (σ t : ℝ) :
    ‖weight X (line σ t)‖ = X ^ (σ - 1 / 2) *
      (((σ + 1) ^ 2 + t ^ 2) / X ^ 2) * Real.exp ((σ / X) ^ 2 - (t / X) ^ 2) := by
  have hs : line σ t + 1 = line (σ + 1) t := by apply Complex.ext <;> simp [line]
  have hd : line σ t / (X : ℂ) = line (σ / X) (t / X) := by
    apply Complex.ext <;> simp [Complex.div_ofReal_re, Complex.div_ofReal_im, line_re, line_im]
  rw [weight, norm_mul, norm_mul, norm_pow, norm_exp, norm_div, norm_real,
    Real.norm_of_nonneg hX.le, Complex.norm_cpow_eq_rpow_re_of_pos hX, div_pow, hs, hd,
    norm_line_sq]
  simp only [Complex.sub_re, div_ofNat_re, one_re, line_re, pow_two, Complex.mul_re, line_im]

private lemma weight_center_lower {X t : ℝ} (hX : 1 ≤ X)
    (ht : t ∈ Set.Icc (X / 2) X) :
    Real.exp (-1) / 4 ≤ ‖weight X (line (1 / 2) t)‖ := by
  have hX' : 0 < X := by positivity
  have hv : 1 / 2 ≤ t / X := (le_div_iff₀ hX').mpr (by linarith [ht.1])
  have hv' : t / X ≤ 1 := (div_le_one hX').mpr ht.2
  have hv2 : 1 / 4 ≤ (t / X) ^ 2 := by nlinarith
  have hE : Real.exp (-1) ≤ Real.exp (((1 / 2 : ℝ) / X) ^ 2 - (t / X) ^ 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hv') (show 0 ≤ 1 + t / X by linarith)]
  rw [weight_norm hX', sub_self, Real.rpow_zero, one_mul]
  have hh : 1 / 4 ≤ (((1 / 2 : ℝ) + 1) ^ 2 + t ^ 2) / X ^ 2 := by
    rw [div_pow] at hv2
    apply hv2.trans
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)
  rw [div_eq_mul_inv, mul_comm]
  exact mul_le_mul (by simpa using hh) hE (by positivity) (by positivity)

private lemma weight_boundary (χ : DirichletCharacter ℂ 4) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ X : ℝ, 1 ≤ X → ∀ t : ℝ,
      (‖weight X (line (- (1 / 2)) t)‖ ≤ D / X ∧
        ‖weight X (line (- (1 / 2)) t)‖ * ‖reflection χ (line (- (1 / 2)) t)‖ ^ 2 ≤ D * X) ∧
      (‖weight X (line (3 / 2) t)‖ ≤ D * X ∧
        ‖weight X (line (3 / 2) t)‖ * ‖reflection χ (line (3 / 2) t)‖ ^ 2 ≤ D / X) := by
  let KL := ((4 / Real.pi) * ‖χ.rootNumber‖) ^ 2
  let KR := ((Real.pi / 4) * ‖χ.rootNumber‖) ^ 2
  let C := 4 * Real.exp (9 / 4)
  let D := 100 * C * (1 + KL + KR)
  have hKL : 0 ≤ KL := sq_nonneg _
  have hKR : 0 ≤ KR := sq_nonneg _
  have hC : 0 < C := by dsimp [C]; positivity
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D, hD0, fun X hX t => ?_⟩
  have hX' : 0 < X := by positivity
  let u := 1 + (t / X) ^ 2
  let E := Real.exp (9 / 4 - (t / X) ^ 2)
  have hu : 1 ≤ u := by dsimp [u]; linarith [sq_nonneg (t / X)]
  have huC : u ^ 2 * E ≤ C := by
    have ht : u ≤ 2 * Real.exp ((t / X) ^ 2 / 2) := by
      dsimp [u]
      linarith [Real.add_one_le_exp ((t / X) ^ 2 / 2)]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht 2)
      (by positivity : 0 ≤ E)).trans_eq ?_
    dsimp [E, C]
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add, mul_assoc, ← Real.exp_add]
    rw [show (t / X) ^ 2 / 2 + (t / X) ^ 2 / 2 + (9 / 4 - (t / X) ^ 2) =
      (9 / 4 : ℝ) by ring]
    norm_num
  have huE : u * E ≤ C :=
    (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity : 0 ≤ E)).trans huC
  have hE : E ≤ C := (le_mul_of_one_le_left (by positivity : 0 ≤ E) hu).trans huE
  have hExp {σ : ℝ} (h1 : -(1 / 2) ≤ σ) (h2 : σ ≤ 3 / 2) :
      Real.exp ((σ / X) ^ 2 - (t / X) ^ 2) ≤ E := by
    apply Real.exp_le_exp.mpr
    have habs : |σ / X| ≤ 3 / 2 := by
      rw [abs_div, abs_of_pos hX', div_le_iff₀ hX']
      have : |σ| ≤ 3 / 2 := abs_le.mpr ⟨by linarith, h2⟩
      nlinarith
    have hh := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs] at hh
    change (σ / X) ^ 2 - (t / X) ^ 2 ≤ 9 / 4 - (t / X) ^ 2
    linarith
  have hpoly {σ : ℝ} (h1 : -(1 / 2) ≤ σ) (h2 : σ ≤ 3 / 2) :
      ((σ + 1) ^ 2 + t ^ 2) / X ^ 2 ≤ 7 * u := by
    have h0 : 0 ≤ σ + 1 := by linarith
    have hσ : σ + 1 ≤ 5 / 2 := by linarith
    have hsq := pow_le_pow_left₀ h0 hσ 2
    have hX2 : 1 ≤ X ^ 2 := by nlinarith
    have hh : (σ + 1) ^ 2 / X ^ 2 ≤ 7 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    rw [add_div, ← div_pow t X 2]
    dsimp [u]
    nlinarith [sq_nonneg (t / X)]
  have hq : ‖line (1 / 4) (t / 2)‖ ^ 2 ≤ X ^ 2 * u := by
    rw [norm_line_sq]
    have he : X ^ 2 * u = X ^ 2 + t ^ 2 := by dsimp [u]; field_simp
    rw [he]
    nlinarith [sq_nonneg t]
  have hqr : ((3 / 2 : ℝ) + 1) ^ 2 + t ^ 2 ≤ 100 * ‖line (1 / 4) (t / 2)‖ ^ 2 := by
    rw [norm_line_sq]
    nlinarith [sq_nonneg t]
  have hq0 : 0 < ‖line (1 / 4) (t / 2)‖ ^ 2 := by rw [norm_line_sq]; positivity
  have hWL : ‖weight X (line (-(1 / 2)) t)‖ ≤ (1 / X) * (7 * u) * E := by
    rw [weight_norm hX', show (-(1 / 2) - 1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one,
      ← one_div X]
    apply mul_le_mul _ (hExp (σ := -(1 / 2)) (by norm_num) (by norm_num))
      (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left (hpoly (σ := -(1 / 2)) (by norm_num) (by norm_num))
      (by positivity)
  have hWR : ‖weight X (line (3 / 2) t)‖ ≤ X * (7 * u) * E := by
    rw [weight_norm hX', show (3 / 2 - 1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
    apply mul_le_mul _ (hExp (σ := 3 / 2) (by norm_num) (by norm_num))
      (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left (hpoly (σ := 3 / 2) (by norm_num) (by norm_num))
      (by positivity)
  have hDl : 7 * C ≤ D := by dsimp [D]; nlinarith
  have hDl' : 7 * KL * C ≤ D := by dsimp [D]; nlinarith
  have hDr' : 100 * KR * C ≤ D := by dsimp [D]; nlinarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine hWL.trans ?_
    calc
      _ = 7 * (u * E) / X := by ring
      _ ≤ D / X := by gcongr; exact (mul_le_mul_of_nonneg_left huE (by norm_num)).trans hDl
  · rw [reflection_left, mul_pow]
    change ‖weight X (line (-(1 / 2)) t)‖ * (KL * ‖line (1 / 4) (t / 2)‖ ^ 2) ≤ _
    calc
      _ ≤ (1 / X * (7 * u) * E) * (KL * (X ^ 2 * u)) := by gcongr
      _ = 7 * KL * (u ^ 2 * E) * X := by field_simp
      _ ≤ D * X := by gcongr; exact (mul_le_mul_of_nonneg_left huC (by positivity)).trans hDl'
  · refine hWR.trans ?_
    calc
      _ = 7 * (u * E) * X := by ring
      _ ≤ D * X := by gcongr; exact (mul_le_mul_of_nonneg_left huE (by norm_num)).trans hDl
  · rw [weight_norm hX', show (3 / 2 - 1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
      reflection_right]
    rw [div_pow ((Real.pi / 4) * ‖χ.rootNumber‖) _ 2]
    change X * (((3 / 2 + 1) ^ 2 + t ^ 2) / X ^ 2) *
      Real.exp (((3 / 2 : ℝ) / X) ^ 2 - (t / X) ^ 2) *
      (KR / ‖line (1 / 4) (t / 2)‖ ^ 2) ≤ _
    calc
      _ = (KR / X) *
          ((((3 / 2 : ℝ) + 1) ^ 2 + t ^ 2) / ‖line (1 / 4) (t / 2)‖ ^ 2) *
          Real.exp (((3 / 2 : ℝ) / X) ^ 2 - (t / X) ^ 2) := by
        have hqne := sq_pos_iff.mp hq0
        field_simp
      _ ≤ KR / X * 100 * C := by
        gcongr
        · exact (div_le_iff₀ hq0).mpr hqr
        · exact (hExp (σ := 3 / 2) (by norm_num) (by norm_num)).trans hE
      _ = 100 * KR * C / X := by ring
      _ ≤ D / X := by gcongr

private lemma cpow_norm_le {x : ℝ} (hx : 0 < x) {z : ℂ} {A : ℝ} (hz : |z.re| ≤ A) :
    ‖(x : ℂ) ^ z‖ ≤ Real.exp (|Real.log x| * A) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, Real.rpow_def_of_pos hx]
  apply Real.exp_le_exp.mpr
  exact (le_abs_self _).trans (by rw [abs_mul]; gcongr)

-- On either side of x = 1, one of the two endpoint integrands dominates throughout the strip.
private lemma mellin_norm_le {f : ℝ → ℂ} {a b : ℝ}
    (ha : MellinConvergent f (a : ℂ)) (hb : MellinConvergent f (b : ℂ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖mellin f s‖ ≤ K := by
  let G (c : ℝ) (x : ℝ) := ‖(x : ℂ) ^ ((c : ℂ) - 1) • f x‖
  let K := ∫ x in Ioi (0 : ℝ), G a x + G b x
  have hG (c : ℝ) (hc : MellinConvergent f (c : ℂ)) : IntegrableOn (G c) (Ioi 0) :=
    hc.norm
  have hK : 0 ≤ K := integral_nonneg (fun x => add_nonneg (norm_nonneg _) (norm_nonneg _))
  refine ⟨K, hK, fun s hsa hsb => ?_⟩
  have hp (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) : ‖(x : ℂ) ^ (s - 1) • f x‖ ≤ G a x + G b x := by
    change 0 < x at hx
    simp only [G, norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx, sub_re, one_re, ofReal_re]
    by_cases hx' : x ≤ 1
    · apply le_add_of_le_of_nonneg _ (by positivity)
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge hx hx' (sub_le_sub_right hsa 1)) (norm_nonneg _)
    · apply le_add_of_nonneg_of_le (by positivity)
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx') (sub_le_sub_right hsb 1))
        (norm_nonneg _)
  have hmeas : AEStronglyMeasurable (fun x : ℝ => ‖(x : ℂ) ^ (s - 1) • f x‖)
      (volume.restrict (Ioi 0)) := by
    have hF : AEStronglyMeasurable f (volume.restrict (Ioi 0)) := by
      have hh : AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ ((a : ℂ) - 1) • f x)
          (volume.restrict (Ioi 0)) := ha.aestronglyMeasurable
      have hm : Measurable (fun x : ℝ => (x : ℂ) ^ (-((a : ℂ) - 1))) := by fun_prop
      refine (hm.aestronglyMeasurable.smul hh).congr ?_
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
      have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (mem_Ioi.mp hx).ne'
      change (x : ℂ) ^ (-((a : ℂ) - 1)) • ((x : ℂ) ^ ((a : ℂ) - 1) • f x) = f x
      rw [smul_smul, ← Complex.cpow_add _ _ hx0, neg_add_cancel, Complex.cpow_zero, one_smul]
    exact ((by fun_prop : Measurable (fun x : ℝ => (x : ℂ) ^ (s - 1))).aestronglyMeasurable.smul
      hF).norm
  have hi := ((hG a ha).add (hG b hb)).mono' hmeas (by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    change ‖‖(x : ℂ) ^ (s - 1) • f x‖‖ ≤ G a x + G b x
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hp x hx)
  unfold mellin
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_mono_on hi ((hG a ha).add (hG b hb)) measurableSet_Ioi hp)

private lemma arch_bounds :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      (∀ s : ℂ, -(1 / 2) ≤ s.re → s.re ≤ 3 / 2 → ‖arch s‖ ≤ A) ∧
      (∀ s : ℂ, -(1 / 2) ≤ s.re → s.re ≤ 3 / 2 → 2 ≤ |s.im| →
        ‖(arch s)⁻¹‖ ≤ B * Real.exp (Real.pi * |s.im| / 2)) := by
  let f (x : ℝ) : ℂ := Real.exp (-x)
  have hc (c : ℝ) (hc : 0 < c) : MellinConvergent f (c : ℂ) := by
    simpa [MellinConvergent, f, smul_eq_mul, mul_comm] using
      (Complex.GammaIntegral_convergent (s := (c : ℂ)) (by simpa using hc))
  obtain ⟨G, hG, hGb⟩ := mellin_norm_le (hc (1 / 4) (by norm_num)) (hc (5 / 4) (by norm_num))
  obtain ⟨B, hB⟩ := Complex.exists_norm_inv_Gamma_le_exp_mul_abs_im (1 / 4) (5 / 4)
  let P := Real.exp (|Real.log Real.pi| * (5 / 4))
  refine ⟨P * G, P * |B|, by positivity, by positivity, ?_, ?_⟩
  · intro s h1 h2
    have ha : (1 / 4 : ℝ) ≤ ((s + 1) / 2).re := by simp [div_ofNat_re]; linarith
    have hb : ((s + 1) / 2).re ≤ (5 / 4 : ℝ) := by simp [div_ofNat_re]; linarith
    rw [arch, Complex.Gammaℝ_def, norm_mul, Complex.Gamma_eq_integral (by linarith),
      Complex.GammaIntegral_eq_mellin]
    gcongr
    · exact cpow_norm_le Real.pi_pos (by
        rw [neg_div, neg_re, abs_neg, abs_of_nonneg (by linarith)]
        exact hb)
    · exact hGb _ ha hb
  · intro s h1 h2 ht
    have ha : (1 / 4 : ℝ) ≤ ((s + 1) / 2).re := by simp [div_ofNat_re]; linarith
    have hb : ((s + 1) / 2).re ≤ (5 / 4 : ℝ) := by simp [div_ofNat_re]; linarith
    have him : |((s + 1) / 2).im| = |s.im| / 2 := by simp [div_ofNat_im, abs_div]
    have hG' := hB ((s + 1) / 2) ha hb (by rw [him]; linarith)
    rw [him, ← mul_div_assoc] at hG'
    have hpi : ‖(Real.pi : ℂ) ^ ((s + 1) / 2)‖ ≤ P :=
      cpow_norm_le Real.pi_pos (by rw [abs_of_nonneg (by linarith)]; exact hb)
    rw [arch, Complex.Gammaℝ_def, mul_inv, neg_div, ← Complex.cpow_neg, neg_neg, norm_mul]
    calc
      _ ≤ P * (|B| * Real.exp (Real.pi * |s.im| / 2)) := by
        gcongr
        exact hG'.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
      _ = _ := by ring

private lemma hurwitz_odd_bounded (a : UnitAddCircle) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, -(1 / 2) ≤ s.re → s.re ≤ 3 / 2 → 2 ≤ |s.im| →
      ‖HurwitzZeta.completedHurwitzZetaOdd a s‖ ≤ C := by
  let P := HurwitzZeta.hurwitzOddFEPair a
  have hc (x : ℝ) : MellinConvergent P.f_modif (x : ℂ) :=
    (P.isStrongFEPair_toStrongFEPair.hasMellin _).1
  obtain ⟨C, hC, hCb⟩ := mellin_norm_le (hc (1 / 4)) (hc (5 / 4))
  refine ⟨(C + ‖P.f₀‖ + ‖P.ε‖ * ‖P.g₀‖) / 2, by positivity, fun s h1 h2 ht => ?_⟩
  let w : ℂ := (s + 1) / 2
  have hw1 : (1 / 4 : ℝ) ≤ w.re := by dsimp [w]; simp [div_ofNat_re]; linarith
  have hw2 : w.re ≤ (5 / 4 : ℝ) := by dsimp [w]; simp [div_ofNat_re]; linarith
  have hwim : 1 ≤ |w.im| := by dsimp [w]; simp [div_ofNat_im, abs_div]; linarith
  have hwa := hwim.trans (abs_im_le_norm w)
  have hwb : 1 ≤ ‖(P.k : ℂ) - w‖ := hwim.trans (by
    simpa using abs_im_le_norm ((P.k : ℂ) - w))
  have h₀ : ‖(1 / w) • P.f₀‖ ≤ ‖P.f₀‖ := by
    rw [norm_smul, norm_div, norm_one]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (by positivity)).2 hwa)
  have h₁ : ‖(P.ε / ((P.k : ℂ) - w)) • P.g₀‖ ≤ ‖P.ε‖ * ‖P.g₀‖ := by
    rw [norm_smul, norm_div]
    exact mul_le_mul_of_nonneg_right (div_le_self (norm_nonneg _) hwb) (norm_nonneg _)
  change ‖P.Λ w / 2‖ ≤ _
  rw [norm_div, norm_ofNat, WeakFEPair.Λ]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add (hCb w hw1 hw2) h₀)) h₁)

private lemma completed_bounded {χ : DirichletCharacter ℂ 4} (hχ : χ ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, -(1 / 2) ≤ s.re → s.re ≤ 3 / 2 → 2 ≤ |s.im| →
      ‖χ.completedLFunction s‖ ≤ C := by
  have hOdd : Function.Odd (χ : ZMod 4 → ℂ) := by
    intro a
    rw [← neg_one_mul, map_mul, (show χ (-1) = -1 from odd_of_ne_one hχ), neg_one_mul]
  choose C hC hCb using fun a : ZMod 4 => hurwitz_odd_bounded (ZMod.toAddCircle a)
  let M := Real.exp (|Real.log 4| * (3 / 2))
  refine ⟨M * ∑ j : ZMod 4, C j,
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hC j), fun s h1 h2 ht => ?_⟩
  change ‖ZMod.completedLFunction (χ : ZMod 4 → ℂ) s‖ ≤ _
  rw [ZMod.completedLFunction_def_odd hOdd, norm_mul]
  apply mul_le_mul
  · exact cpow_norm_le (by norm_num : (0 : ℝ) < 4) (by
      rw [neg_re, abs_neg]
      exact abs_le.mpr ⟨by linarith, h2⟩)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (χ.norm_le_one _) (norm_nonneg _)).trans
      (by simpa using hCb j s h1 h2 ht)
  · positivity
  · positivity

private def exponentialGrowth (F : ℂ → ℂ) : Prop :=
  ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ s : ℂ, -(1 / 2) ≤ s.re → s.re ≤ 3 / 2 → 2 ≤ |s.im| →
    ‖F s‖ ≤ C * Real.exp (K * |s.im|)

private lemma exponentialGrowth.of_bound {F : ℂ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ s : ℂ, -(1 / 2) ≤ s.re → s.re ≤ 3 / 2 → ‖F s‖ ≤ C) :
    exponentialGrowth F := by
  refine ⟨C, 0, hC, le_rfl, fun s h1 h2 _ => ?_⟩
  simpa using h s h1 h2

private lemma exponentialGrowth.mul {F G : ℂ → ℂ} (hF : exponentialGrowth F)
    (hG : exponentialGrowth G) : exponentialGrowth (fun s => F s * G s) := by
  obtain ⟨A, K, hA, hK, hF⟩ := hF
  obtain ⟨B, J, hB, hJ, hG⟩ := hG
  refine ⟨A * B, K + J, by positivity, by positivity, fun s h1 h2 ht => ?_⟩
  rw [norm_mul]
  calc
    _ ≤ (A * Real.exp (K * |s.im|)) * (B * Real.exp (J * |s.im|)) := by
      gcongr
      · exact hF s h1 h2 ht
      · exact hG s h1 h2 ht
    _ = _ := by rw [add_mul, Real.exp_add]; ring

private lemma exponentialGrowth.sub {F G : ℂ → ℂ} (hF : exponentialGrowth F)
    (hG : exponentialGrowth G) : exponentialGrowth (fun s => F s - G s) := by
  obtain ⟨A, K, hA, hK, hF⟩ := hF
  obtain ⟨B, J, hB, hJ, hG⟩ := hG
  refine ⟨A + B, max K J, by positivity, hK.trans (le_max_left _ _), fun s h1 h2 ht => ?_⟩
  refine (norm_sub_le _ _).trans (le_trans (add_le_add (hF s h1 h2 ht) (hG s h1 h2 ht)) ?_)
  rw [add_mul]
  gcongr <;> first | exact le_max_left _ _ | exact le_max_right _ _

private lemma growth_lFunction {χ : DirichletCharacter ℂ 4} (hχ : χ ≠ 1) :
    exponentialGrowth χ.LFunction := by
  obtain ⟨C, hC, hCb⟩ := completed_bounded hχ
  obtain ⟨_, B, _, hB, _, hBb⟩ := arch_bounds
  refine ⟨C * B, Real.pi / 2, by positivity, by positivity, fun s h1 h2 ht => ?_⟩
  rw [χ.LFunction_eq_completed_div_gammaFactor s (.inr (by decide)),
    (odd_of_ne_one hχ).gammaFactor_def, ← arch, div_eq_mul_inv, norm_mul]
  rw [mul_assoc, div_mul_eq_mul_div]
  gcongr
  · exact hCb s h1 h2 ht
  · exact hBb s h1 h2 ht

private lemma growth_reflection (χ : DirichletCharacter ℂ 4) :
    exponentialGrowth (reflection χ) := by
  obtain ⟨A, B, hA, hB, hAb, hBb⟩ := arch_bounds
  let M := Real.exp (|Real.log 4| * 1)
  refine ⟨M * ‖χ.rootNumber‖ * A * B, Real.pi / 2, by positivity, by positivity, ?_⟩
  intro s h1 h2 ht
  have hcp : ‖(4 : ℂ) ^ (1 / 2 - s)‖ ≤ M :=
    cpow_norm_le (by norm_num : (0 : ℝ) < 4) (by
      simp only [sub_re, div_ofNat_re, one_re]
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
  have hab : ‖arch (1 - s)‖ ≤ A := hAb _ (by simp; linarith) (by simp; linarith)
  rw [reflection, norm_mul, norm_mul, norm_div, div_eq_mul_inv ‖arch (1 - s)‖, ← norm_inv]
  calc
    _ ≤ (M * ‖χ.rootNumber‖) * (A * (B * Real.exp (Real.pi * |s.im| / 2))) := by
      gcongr
      exact hBb s h1 h2 ht
    _ = _ := by rw [div_mul_eq_mul_div]; ring

private lemma growth_polynomial (l N : ℕ) (d : ℕ → ℂ) (reflect : Bool) :
    exponentialGrowth (fun s => polynomial l N d (if reflect then 1 - s else s)) := by
  let K := ∑ n ∈ Finset.Ioc l N, ‖d n‖ * Real.exp (|Real.log n| * (3 / 2))
  apply exponentialGrowth.of_bound (C := K) (by positivity)
  intro s h1 h2
  unfold polynomial
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_mul, norm_exp]
  gcongr
  simp only [mul_re, neg_re, ofReal_re, neg_im, ofReal_im, neg_zero, zero_mul, sub_zero]
  have h : |(if reflect then 1 - s else s).re| ≤ 3 / 2 := by
    cases reflect <;> simp only [Bool.false_eq_true, ↓reduceIte, sub_re, one_re] <;>
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact (le_abs_self _).trans (by rw [abs_mul, abs_neg]; gcongr)

private lemma gaussian_bounded {F : ℂ → ℂ} (hF : ContinuousOn F openStrip)
    (hg : exponentialGrowth F) {X : ℝ} (hX : 1 ≤ X) :
    ∃ C : ℝ, ∀ s : ℂ, -(1 / 2) ≤ s.re → s.re ≤ 3 / 2 → ‖weight X s * F s‖ ≤ C := by
  have hX0 : 0 < X := by positivity
  let rectangle := (fun x : ℝ × ℝ => (x.1 : ℂ) + (x.2 : ℂ) * I) ''
    (Set.Icc (-(1 / 2) : ℝ) (3 / 2) ×ˢ Set.Icc (-2 : ℝ) 2)
  have hc : IsCompact rectangle := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hsub : rectangle ⊆ openStrip := by
    rintro _ ⟨⟨a, b⟩, ⟨ha, _⟩, rfl⟩
    change -1 < (line a b).re ∧ (line a b).re < 2
    rw [line_re]
    constructor <;> linarith [ha.1, ha.2]
  obtain ⟨C₀, hC₀⟩ := hc.exists_bound_of_continuousOn
    (((differentiable_weight hX0).continuous.continuousOn.mul hF).mono hsub)
  obtain ⟨A, B, hA, hB, hg⟩ := hg
  let C₁ := X * 7 * A * Real.exp (9 / 4 + ((B * X) ^ 2 / 2))
  refine ⟨max C₀ C₁, fun s h1 h2 => ?_⟩
  have hs : line s.re s.im = s := by apply Complex.ext <;> simp [line_re, line_im]
  by_cases ht : |s.im| ≤ 2
  · exact (hC₀ s ⟨(s.re, s.im), ⟨⟨h1, h2⟩, abs_le.mp ht⟩, hs⟩).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    have h₁ : X ^ (s.re - 1 / 2) ≤ X := by
      calc
        _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
        _ = _ := Real.rpow_one X
    have h₂ : ((s.re + 1) ^ 2 + s.im ^ 2) / X ^ 2 ≤
        7 * Real.exp ((s.im / X) ^ 2 / 2) := by
      have H : (s.re + 1) ^ 2 ≤ (5 / 2 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      have hX2 : 1 ≤ X ^ 2 := by nlinarith
      have hp : (s.re + 1) ^ 2 / X ^ 2 ≤ 7 :=
        (div_le_iff₀ (by positivity)).2 (by linarith)
      rw [add_div, ← div_pow s.im X 2]
      linarith [Real.add_one_le_exp ((s.im / X) ^ 2 / 2), sq_nonneg (s.im / X)]
    have h₃ : (s.re / X) ^ 2 ≤ (9 / 4 : ℝ) := by
      have ha : |s.re / X| ≤ 3 / 2 := by
        rw [abs_div, abs_of_pos hX0, div_le_iff₀ hX0]
        have : |s.re| ≤ 3 / 2 := abs_le.mpr ⟨by linarith, h2⟩
        nlinarith
      have hsq := pow_le_pow_left₀ (abs_nonneg _) ha 2
      rw [sq_abs] at hsq
      norm_num at hsq
      linarith
    have him : s.im / X = (|s.im| / X) ∨ s.im / X = -(|s.im| / X) := by
      rcases le_total 0 s.im with h | h
      · exact .inl (by rw [abs_of_nonneg h])
      · exact .inr (by rw [abs_of_nonpos h]; ring)
    have hc : B * |s.im| - (s.im / X) ^ 2 / 2 ≤ (B * X) ^ 2 / 2 := by
      have he : (B * X) * (|s.im| / X) = B * |s.im| := by field_simp
      rcases him with h | h <;> rw [h] <;>
        nlinarith only [he, sq_nonneg ((B * X) - (|s.im| / X))]
    rw [norm_mul, ← hs, weight_norm hX0, hs]
    calc
      _ ≤ (X * (7 * Real.exp ((s.im / X) ^ 2 / 2)) *
          Real.exp ((s.re / X) ^ 2 - (s.im / X) ^ 2)) * (A * Real.exp (B * |s.im|)) := by
        gcongr
        exact hg s h1 h2 (le_of_not_ge ht)
      _ = X * 7 * A * Real.exp ((s.re / X) ^ 2 + B * |s.im| - (s.im / X) ^ 2 / 2) := by
        rw [show (s.re / X) ^ 2 + B * |s.im| - (s.im / X) ^ 2 / 2 =
          ((s.im / X) ^ 2 / 2 + ((s.re / X) ^ 2 - (s.im / X) ^ 2)) + B * |s.im| by ring,
          Real.exp_add, Real.exp_add]
        ring
      _ ≤ C₁ := by dsimp [C₁]; gcongr; linarith

private lemma moment_le_of_norm_le {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    {a b D : ℝ} (hab : a ≤ b) (h : ∀ t ∈ Set.Icc a b, ‖f t‖ ≤ D * ‖g t‖) :
    (∫ t in a..b, ‖f t‖ ^ 2) ≤ D ^ 2 * ∫ t in a..b, ‖g t‖ ^ 2 := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hab
    (hf.norm.pow 2 |>.intervalIntegrable _ _)
    (hg.norm.pow 2 |>.const_mul _ |>.intervalIntegrable _ _)
  intro t ht
  change ‖f t‖ ^ 2 ≤ D ^ 2 * ‖g t‖ ^ 2
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (h t ht) 2

private lemma moment_le_two {f g h : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) {a b : ℝ} (hab : a ≤ b)
    (hp : ∀ t ∈ Set.Icc a b, ‖h t‖ ≤ ‖f t‖ + ‖g t‖) :
    (∫ t in a..b, ‖h t‖ ^ 2) ≤
      2 * ((∫ t in a..b, ‖f t‖ ^ 2) + ∫ t in a..b, ‖g t‖ ^ 2) := by
  have hfi : IntervalIntegrable (fun t => ‖f t‖ ^ 2) volume a b :=
    (hf.norm.pow 2).intervalIntegrable a b
  have hgi : IntervalIntegrable (fun t => ‖g t‖ ^ 2) volume a b :=
    (hg.norm.pow 2).intervalIntegrable a b
  rw [← intervalIntegral.integral_add hfi hgi, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hab (hh.norm.pow 2 |>.intervalIntegrable _ _)
    ((hf.norm.pow 2 |>.add (hg.norm.pow 2)).const_mul _ |>.intervalIntegrable _ _)
  intro t ht
  change ‖h t‖ ^ 2 ≤ 2 * (‖f t‖ ^ 2 + ‖g t‖ ^ 2)
  have he := pow_le_pow_left₀ (norm_nonneg _) (hp t ht) 2
  nlinarith [sq_nonneg (‖f t‖ - ‖g t‖)]

private lemma short_moment {δ : ℝ} (hδ : 0 < δ) (χ : DirichletCharacter ℂ 4)
    {N : ℕ} (hN : 0 < N) {σ : ℝ} (hσ : σ = -(1 / 2) ∨ σ = 1 / 2)
    {a b : ℝ} (hab : a ≤ b) (hlen : b - a ≤ N) :
    (∫ t in a..b, ‖polynomial 0 N (coefficient χ) (line σ t)‖ ^ 2) ≤
      (5 * (1 + 5 / δ) ^ 5) * ((N : ℝ) ^ (1 - 2 * σ) * (N : ℝ) ^ (1 + δ)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hp := polynomial_moment (norm_coefficient_le χ) (l := 0) (σ := σ)
    (A := (N : ℝ) ^ (1 - 2 * σ)) (by positivity) (by
      intro n hn
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (mem_Ioc.mp hn).2)
        (by rcases hσ with rfl | rfl <;> norm_num)) hab hlen
  refine hp.trans ((mul_le_mul_of_nonneg_left
    (log_power_le hδ (x := N) (by exact_mod_cast hN)) (by positivity)).trans_eq ?_)
  rw [Real.rpow_add hN', Real.rpow_one]
  ring

private lemma moment_on_scale {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1)
    {χ : DirichletCharacter ℂ 4} (hχ : χ ≠ 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ N : ℕ, 0 < N →
      (∫ t in ((N : ℝ) / 2)..(N : ℝ), ‖χ.LFunction (line (1 / 2) t)‖ ^ 4) ≤
        A * (N : ℝ) ^ (1 + δ) := by
  obtain ⟨K, hK, htail⟩ := tail_moment hδ hδ₁
  obtain ⟨D, hD, hweight⟩ := weight_boundary χ
  let U : ℝ := 5 * (1 + 5 / δ) ^ 5
  let B : ℝ := 2 * D ^ 2 * (K + U)
  let c : ℝ := Real.exp (-1) / 4
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨2 * (c⁻¹ ^ 2 * B + 2 * (U + ‖χ.rootNumber‖ ^ 4 * U)), by positivity, ?_⟩
  intro N hN
  let X : ℝ := N
  let Z := X ^ (1 + δ)
  have hX : 1 ≤ X := by
    change (1 : ℝ) ≤ (N : ℝ)
    exact_mod_cast (show (1 : ℕ) ≤ N from hN)
  have hX0 : 0 < X := by positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  let P := polynomial 0 N (coefficient χ)
  let Q := polynomial 0 N (coefficient χ⁻¹)
  let L := χ.LFunction
  let L' := (χ⁻¹).LFunction
  let J := reflection χ
  let R (z : ℂ) := L z ^ 2 - P z - J z ^ 2 * Q (1 - z)
  let F (z : ℂ) := weight X z * R z
  have hne : χ⁻¹ ≠ 1 := by simpa using hχ
  have hL : Differentiable ℂ L := χ.differentiable_LFunction hχ
  have hL' : Differentiable ℂ L' := (χ⁻¹).differentiable_LFunction hne
  have hP : Differentiable ℂ P := differentiable_polynomial _ _ _
  have hQ : Differentiable ℂ Q := differentiable_polynomial _ _ _
  have hJ : DifferentiableOn ℂ J openStrip := reflection_differentiableOn χ
  have hR : DifferentiableOn ℂ R openStrip := by
    have hQr := hQ.comp (by fun_prop : Differentiable ℂ (fun z : ℂ => 1 - z))
    exact ((hL.pow 2).sub hP).differentiableOn.sub ((hJ.pow 2).mul hQr.differentiableOn)
  have hF : DifferentiableOn ℂ F openStrip := (differentiable_weight hX0).differentiableOn.mul hR
  have hRg : exponentialGrowth R := by
    have hLg := growth_lFunction hχ
    have hPg : exponentialGrowth P := growth_polynomial 0 N (coefficient χ) false
    have hQg : exponentialGrowth (fun z => Q (1 - z)) :=
      growth_polynomial 0 N (coefficient χ⁻¹) true
    have hJg := growth_reflection χ
    dsimp only [R]
    simp only [pow_two]
    exact ((hLg.mul hLg).sub hPg).sub ((hJg.mul hJg).mul hQg)
  have hFb := gaussian_bounded hR.continuousOn hRg hX
  have hc₁ (σ : ℝ) : Continuous (line σ) := by unfold line; fun_prop
  have hσin {σ : ℝ} (hσ : -(1 / 2) ≤ σ ∧ σ ≤ 3 / 2) (t : ℝ) :
      line σ t ∈ openStrip := by
    change -1 < (line σ t).re ∧ (line σ t).re < 2
    rw [line_re]
    constructor <;> linarith [hσ.1, hσ.2]
  have hℓ {σ : ℝ} (hσ : -(1 / 2) ≤ σ ∧ σ ≤ 3 / 2) {G : ℂ → ℂ}
      (hG : ContinuousOn G openStrip) : Continuous (fun t => G (line σ t)) :=
    hG.comp_continuous (hc₁ σ) (hσin hσ)
  have hcontF {σ : ℝ} (hσ : -(1 / 2) ≤ σ ∧ σ ≤ 3 / 2) :
      Continuous (fun t => F (line σ t)) := hℓ hσ hF.continuousOn
  have hcontR {σ : ℝ} (hσ : -(1 / 2) ≤ σ ∧ σ ≤ 3 / 2) :
      Continuous (fun t => R (line σ t)) := hℓ hσ hR.continuousOn
  have hJL : Continuous (fun t => J (line (-(1 / 2)) t)) :=
    hℓ (by norm_num) hJ.continuousOn
  have hJR : Continuous (fun t => J (line (3 / 2) t)) :=
    hℓ (by norm_num) hJ.continuousOn
  have hJC : Continuous (fun t => J (line (1 / 2) t)) :=
    hℓ (by norm_num) hJ.continuousOn
  have hW (σ : ℝ) : Continuous (fun t => weight X (line σ t)) :=
    (differentiable_weight hX0).continuous.comp (hc₁ σ)
  have hz : X ^ (δ - 1) = Z / X ^ 2 := by
    dsimp only [Z]
    rw [← Real.rpow_two, ← Real.rpow_sub hX0]
    congr 1
    ring
  have ht₁ {a b : ℝ} (hab : a ≤ b) (hlen : b - a ≤ X) :
      (∫ t in a..b, ‖L (line (3 / 2) t) ^ 2 - P (line (3 / 2) t)‖ ^ 2) ≤ K * Z / X ^ 2 := by
    refine (htail χ N hN a b hab hlen).trans_eq ?_
    change K * X ^ (δ - 1) = _
    rw [hz]
    ring
  have ht₂ {a b : ℝ} (hab : a ≤ b) (hlen : b - a ≤ X) :
      (∫ t in a..b, ‖L' (line (3 / 2) (-t)) ^ 2 - Q (line (3 / 2) (-t))‖ ^ 2) ≤ K * Z / X ^ 2 := by
    rw [intervalIntegral.integral_comp_neg
      (f := fun t => ‖L' (line (3 / 2) t) ^ 2 - Q (line (3 / 2) t)‖ ^ 2)]
    refine (htail χ⁻¹ N hN (-b) (-a) (by linarith) (by linarith)).trans_eq ?_
    change K * X ^ (δ - 1) = _
    rw [hz]
    ring
  have hp₁ {a b : ℝ} (hab : a ≤ b) (hlen : b - a ≤ X) :
      (∫ t in a..b, ‖P (line (-(1 / 2)) t)‖ ^ 2) ≤ U * X ^ 2 * Z := by
    refine (short_moment hδ χ hN (.inl rfl) hab hlen).trans_eq ?_
    norm_num [U, Z, X, Real.rpow_two]
    ring
  have hp₂ {a b : ℝ} (hab : a ≤ b) (hlen : b - a ≤ X) :
      (∫ t in a..b, ‖Q (line (-(1 / 2)) (-t))‖ ^ 2) ≤ U * X ^ 2 * Z := by
    rw [intervalIntegral.integral_comp_neg (f := fun t => ‖Q (line (-(1 / 2)) t)‖ ^ 2)]
    refine (short_moment hδ χ⁻¹ hN (.inl rfl) (a := -b) (b := -a) (by linarith)
      (by linarith)).trans_eq ?_
    norm_num [U, Z, X, Real.rpow_two]
    ring
  have hp₃ {a b : ℝ} (hab : a ≤ b) (hlen : b - a ≤ X) :
      (∫ t in a..b, ‖P (line (1 / 2) t)‖ ^ 2) ≤ U * Z := by
    simpa [U, Z, X] using short_moment hδ χ hN (.inr rfl) hab hlen
  have hp₄ {a b : ℝ} (hab : a ≤ b) (hlen : b - a ≤ X) :
      (∫ t in a..b, ‖Q (line (1 / 2) (-t))‖ ^ 2) ≤ U * Z := by
    rw [intervalIntegral.integral_comp_neg (f := fun t => ‖Q (line (1 / 2) t)‖ ^ 2)]
    simpa [U, Z, X] using
      short_moment hδ χ⁻¹ hN (.inr rfl) (a := -b) (b := -a) (by linarith) (by linarith)
  -- On the left edge the functional equation writes F as a weighted reflected tail
  -- minus a weighted polynomial. The weights contribute factors X and 1/X respectively.
  have hb₁ {a b : ℝ} (hab : a ≤ b) (hlen : b - a ≤ X) :
      (∫ t in a..b, ‖F (line (-(1 / 2)) t)‖ ^ 2) ≤ B * Z := by
    let ℓ := line (-(1 / 2))
    let p (t : ℝ) := P (ℓ t)
    let q (t : ℝ) := L' (line (3 / 2) (-t)) ^ 2 - Q (line (3 / 2) (-t))
    let f (t : ℝ) := weight X (ℓ t) * p t
    let g (t : ℝ) := (weight X (ℓ t) * J (ℓ t) ^ 2) * q t
    have hp : Continuous p := hP.continuous.comp (hc₁ _)
    have hq : Continuous q :=
      ((hL'.continuous.comp ((hc₁ _).comp continuous_neg)).pow 2).sub
        (hQ.continuous.comp ((hc₁ _).comp continuous_neg))
    have hf : Continuous f := (hW _).mul hp
    have hg : Continuous g := ((hW _).mul (hJL.pow 2)).mul hq
    have hfs := moment_le_of_norm_le hf hp hab (D := D / X) (fun t _ => by
      dsimp [f]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hweight X hX t).1.1 (norm_nonneg _))
    have hgs := moment_le_of_norm_le hg hq hab (D := D * X) (fun t _ => by
      dsimp [g]
      rw [norm_mul, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (hweight X hX t).1.2 (norm_nonneg _))
    have hnorm (t : ℝ) : ‖F (ℓ t)‖ ≤ ‖f t‖ + ‖g t‖ := by
      have hEq : F (ℓ t) = g t - f t := by
        dsimp [F, R, f, g, p, q, L, L', J]
        rw [reflection_eq hχ (hσin (by norm_num : -(1 / 2 : ℝ) ≤ -(1 / 2) ∧
          -(1 / 2 : ℝ) ≤ 3 / 2) t), reflect_line]
        norm_num only [show (1 - -(1 / 2) : ℝ) = 3 / 2 by norm_num]
        ring
      rw [hEq, add_comm]
      exact norm_sub_le _ _
    refine (moment_le_two hf hg (hcontF (by norm_num)) hab (fun t _ => hnorm t)).trans ?_
    have hp' := hfs.trans (mul_le_mul_of_nonneg_left (hp₁ hab hlen) (sq_nonneg _))
    have hq' := hgs.trans (mul_le_mul_of_nonneg_left (ht₂ hab hlen) (sq_nonneg _))
    refine (mul_le_mul_of_nonneg_left (add_le_add hp' hq') (by norm_num)).trans_eq ?_
    dsimp [B]
    field_simp
    ring
  -- On the right edge the tail comes from L² itself and the polynomial is reflected.
  have hb₂ {a b : ℝ} (hab : a ≤ b) (hlen : b - a ≤ X) :
      (∫ t in a..b, ‖F (line (3 / 2) t)‖ ^ 2) ≤ B * Z := by
    let ℓ := line (3 / 2)
    let p (t : ℝ) := L (ℓ t) ^ 2 - P (ℓ t)
    let q (t : ℝ) := Q (line (-(1 / 2)) (-t))
    let f (t : ℝ) := weight X (ℓ t) * p t
    let g (t : ℝ) := (weight X (ℓ t) * J (ℓ t) ^ 2) * q t
    have hp : Continuous p := ((hL.continuous.comp (hc₁ _)).pow 2).sub (hP.continuous.comp (hc₁ _))
    have hq : Continuous q := hQ.continuous.comp ((hc₁ _).comp continuous_neg)
    have hf : Continuous f := (hW _).mul hp
    have hg : Continuous g := ((hW _).mul (hJR.pow 2)).mul hq
    have hfs := moment_le_of_norm_le hf hp hab (D := D * X) (fun t _ => by
      dsimp [f]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hweight X hX t).2.1 (norm_nonneg _))
    have hgs := moment_le_of_norm_le hg hq hab (D := D / X) (fun t _ => by
      dsimp [g]
      rw [norm_mul, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (hweight X hX t).2.2 (norm_nonneg _))
    have hnorm (t : ℝ) : ‖F (ℓ t)‖ ≤ ‖f t‖ + ‖g t‖ := by
      have hEq : F (ℓ t) = f t - g t := by
        dsimp [F, R, f, g, p, q]
        rw [reflect_line]
        norm_num only [show (1 - 3 / 2 : ℝ) = -(1 / 2) by norm_num]
        ring
      rw [hEq]
      exact norm_sub_le _ _
    refine (moment_le_two hf hg (hcontF (by norm_num)) hab (fun t _ => hnorm t)).trans ?_
    have hp' := hfs.trans (mul_le_mul_of_nonneg_left (ht₁ hab hlen) (sq_nonneg _))
    have hq' := hgs.trans (mul_le_mul_of_nonneg_left (hp₂ hab hlen) (sq_nonneg _))
    refine (mul_le_mul_of_nonneg_left (add_le_add hp' hq') (by norm_num)).trans_eq ?_
    dsimp [B]
    field_simp
  have hhalf : X / 2 ≤ X := by linarith
  have hshort : X - X / 2 ≤ X := by linarith
  -- Interpolate on the strip, remove the weight on [X/2, X], then add back both polynomials.
  have hmiddle := integral_norm_sq_middle hF hhalf hFb (B := B * Z) (by
    rintro σ (rfl | rfl) v
    · exact hb₁ (by linarith) (by linarith)
    · exact hb₂ (by linarith) (by linarith))
  let ℓ := line (1 / 2)
  let p (t : ℝ) := P (ℓ t)
  let q (t : ℝ) := Q (ℓ (-t))
  let g (t : ℝ) := J (ℓ t) ^ 2 * q t
  have hp : Continuous p := hP.continuous.comp (hc₁ _)
  have hq : Continuous q := hQ.continuous.comp ((hc₁ _).comp continuous_neg)
  have hg : Continuous g := (hJC.pow 2).mul hq
  have hpq := moment_le_two hp hg (hp.add hg) hhalf (fun t _ => norm_add_le _ _)
  have hgb := moment_le_of_norm_le hg hq hhalf (D := ‖χ.rootNumber‖ ^ 2)
    (fun t _ => by dsimp [g, ℓ]; rw [norm_mul, norm_pow, reflection_center])
  have hpb := hp₃ hhalf hshort
  have hqb := hp₄ hhalf hshort
  have hg' := hgb.trans (mul_le_mul_of_nonneg_left hqb (sq_nonneg _))
  have hPG := hpq.trans (mul_le_mul_of_nonneg_left (add_le_add hpb hg') (by norm_num))
  have hR' := moment_le_of_norm_le
    (hcontR (σ := 1 / 2) (by norm_num)) (hcontF (σ := 1 / 2) (by norm_num)) hhalf
    (D := c⁻¹) (fun t ht => by
      dsimp only [F]
      rw [norm_mul]
      have hh : 1 ≤ c⁻¹ * ‖weight X (line (1 / 2) t)‖ := by
        rw [inv_mul_eq_div, le_div_iff₀ hc, one_mul]
        exact weight_center_lower hX ht
      calc
        _ ≤ (c⁻¹ * ‖weight X (line (1 / 2) t)‖) * ‖R (line (1 / 2) t)‖ :=
          le_mul_of_one_le_left (norm_nonneg _) hh
        _ = _ := by ring)
  have hRB := hR'.trans (mul_le_mul_of_nonneg_left hmiddle (sq_nonneg _))
  have hLcont : Continuous (fun t => L (ℓ t) ^ 2) :=
    (hL.continuous.comp (hc₁ _)).pow 2
  have hnorm (t : ℝ) : ‖L (ℓ t) ^ 2‖ ≤ ‖R (ℓ t)‖ + ‖p t + g t‖ := by
    have he : L (ℓ t) ^ 2 = R (ℓ t) + (p t + g t) := by
      dsimp [R, p, g, q, ℓ]
      rw [reflect_line]
      norm_num only [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
      ring
    rw [he]
    exact norm_add_le _ _
  have hlast := moment_le_two (hcontR (by norm_num)) (hp.add hg) hLcont hhalf (fun t _ => hnorm t)
  have heq (t : ℝ) : ‖L (ℓ t) ^ 2‖ ^ 2 = ‖L (ℓ t)‖ ^ 4 := by rw [norm_pow, ← pow_mul]
  simp_rw [heq] at hlast
  refine hlast.trans ((mul_le_mul_of_nonneg_left (add_le_add hRB hPG) (by norm_num)).trans_eq ?_)
  ring

private lemma moment_global {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1)
    {χ : DirichletCharacter ℂ 4} (hχ : χ ≠ 1) :
    ∃ C : ℝ, ∀ T : ℝ, 1 ≤ T →
      (∫ t in (1 : ℝ)..T, ‖χ.LFunction (line (1 / 2) t)‖ ^ 4) ≤ C * T ^ (1 + δ) := by
  obtain ⟨A, hA, hbound⟩ := moment_on_scale hδ hδ₁ hχ
  let f (t : ℝ) := ‖χ.LFunction (line (1 / 2) t)‖ ^ 4
  have hc : Continuous f :=
    ((χ.differentiable_LFunction hχ).continuous.comp (by unfold line; fun_prop)).norm.pow 4
  have hf : ∀ t, 0 ≤ f t := fun _ => by dsimp [f]; positivity
  have hp : 0 ≤ 1 + δ := by linarith
  have ht (n : ℕ) : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hd (n : ℕ) : (∫ t in (1 : ℝ)..((2 : ℝ) ^ n), f t) ≤
      2 * A * ((2 : ℝ) ^ n) ^ (1 + δ) := by
    induction n with
    | zero => simp [mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hA]
    | succ n ih =>
      have h := hbound (2 ^ (n + 1)) (by positivity)
      push_cast at h
      have he : (2 : ℝ) ^ (n + 1) / 2 = 2 ^ n := by rw [pow_succ]; ring
      rw [he] at h
      change (∫ t in ((2 : ℝ) ^ n)..((2 : ℝ) ^ (n + 1)), f t) ≤ _ at h
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable _ ((2 : ℝ) ^ n)) (hc.intervalIntegrable _ _)]
      have hscale : 2 * ((2 : ℝ) ^ n) ^ (1 + δ) ≤ ((2 : ℝ) ^ (n + 1)) ^ (1 + δ) := by
        rw [pow_succ, Real.mul_rpow (by positivity) (by norm_num : 0 ≤ (2 : ℝ))]
        have hbase : (2 : ℝ) ≤ (2 : ℝ) ^ (1 + δ) := by
          calc
            _ = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        rw [mul_comm (2 : ℝ)]
        exact mul_le_mul_of_nonneg_left hbase (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hscale hA]
  refine ⟨2 * A * (2 : ℝ) ^ (1 + δ), fun T hT => ?_⟩
  have hex : ∃ n : ℕ, T ≤ (2 : ℝ) ^ n := by
    have htop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2 : ℝ))
    exact ((htop.eventually_ge_atTop T).exists)
  let n := Nat.find hex
  have hn : T ≤ (2 : ℝ) ^ n := Nat.find_spec hex
  have h2 : (2 : ℝ) ^ n ≤ 2 * T := by
    cases hn' : n with
    | zero => simp; linarith
    | succ k =>
      have hk : k < Nat.find hex := by change k < n; omega
      have hh : ¬ T ≤ (2 : ℝ) ^ k := Nat.find_min hex hk
      rw [pow_succ]
      linarith
  calc
    _ ≤ ∫ t in (1 : ℝ)..((2 : ℝ) ^ n), f t :=
      intervalIntegral.integral_mono_interval le_rfl hT hn
        (Filter.Eventually.of_forall hf) (hc.intervalIntegrable _ _)
    _ ≤ 2 * A * ((2 : ℝ) ^ n) ^ (1 + δ) := hd n
    _ ≤ 2 * A * (2 * T) ^ (1 + δ) := by gcongr
    _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity)]; ring

end

@[expose] public section

open NumberField

/-- **Fourth moment of the $L$-function modulo $4$.** Let $\chi$ be a nontrivial Dirichlet
character modulo $4$ and let $\varepsilon > 0$. Then there is a real constant $C$ such that for
every real $T \ge 1$, $\int_1^T |L(1/2 + it, \chi)|^4 \, dt \le C\, T^{1 + \varepsilon}$.

Source: Naveen K. Godara and Prashant Tiwari, *The Higher Power Moments of the Coefficients of
the Dedekind Zeta Function over a Polynomial in Six Variables*, INTEGERS 25 (2025), Article
A101, Lemma 5, third display (`integers-2025-A101-lem-5`). -/
public theorem dirichletLFunction_mod_four_fourth_moment_le {ε : ℝ} (hε : 0 < ε)
    (χ : DirichletCharacter ℂ 4) (hχ : χ ≠ 1) :
    ∃ C : ℝ, ∀ T : ℝ, 1 ≤ T →
      ∫ t in (1 : ℝ)..T, ‖χ.LFunction (1 / 2 + t * I)‖ ^ 4 ≤ C * T ^ (1 + ε) := by
  let δ := min ε (1 / 2)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδ₁ : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨C, hC⟩ := moment_global hδ hδ₁ hχ
  refine ⟨|C|, fun T hT => ?_⟩
  have h := hC T hT
  simp only [line, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at h
  refine h.trans ?_
  calc
    _ ≤ |C| * T ^ (1 + δ) := by gcongr; exact le_abs_self C
    _ ≤ _ := by gcongr; exact min_le_left _ _

end

end MetaMathlibExt
