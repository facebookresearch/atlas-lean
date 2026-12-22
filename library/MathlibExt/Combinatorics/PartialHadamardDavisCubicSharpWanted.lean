/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.PartialHadamard

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharpness of the cubic threshold for partial Hadamard matrices

`MathlibExt.Combinatorics.PartialHadamardWanted.davisCubicSharp_wanted` provides a Lean proof
ruling out every exponent below three for the partial Hadamard leading term
(Damek Davis, *Counting partial Hadamard matrices in the cubic regime*, arXiv:2603.30013,
Theorem 1.1; the frozen theorem docstring preserves the original wanted-file wording). We compare counts at a common
width by Fourier inversion for one added row. The quartic term in the cosine
bound gives a loss which accumulates over a doubling of the row count.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PartialHadamardWanted

open MathlibExt.Combinatorics.PartialHadamard
open Real MeasureTheory Finset Filter Topology

noncomputable section

private abbrev Row (m : ℕ) := Fin m → Fin 2
private abbrev Mat (d m : ℕ) := Fin d → Row m
private abbrev Good (d m : ℕ) := { A : Mat d m // IsPartialHadamard A }

variable {d m : ℕ}

private def dot (x y : Row m) : ℤ := ∑ j, signVal (x j) * signVal (y j)

private def phase (θ : Fin d → ℝ) (x : Row d) : ℝ := ∑ i, θ i * signVal (x i)

private def cube (d : ℕ) := Set.univ.pi fun _ : Fin d => Set.Icc (-(π / 4)) (π / 4)

private def χ (x : ℝ) := Complex.exp (x * Complex.I)

private lemma χ_add (x y : ℝ) : χ (x + y) = χ x * χ y := by
  simp [χ, add_mul, Complex.exp_add]

private lemma χ_sum {ι : Type} [Fintype ι] (x : ι → ℝ) :
    χ (∑ i, x i) = ∏ i, χ (x i) := by
  simp [χ, sum_mul, Complex.exp_sum]

private lemma signs (θ : Fin d → ℝ) :
    ∑ x : Row d, χ (phase θ x) = ↑((2 : ℝ) ^ d * ∏ i, cos (θ i)) := by
  simp only [phase, χ_sum]
  rw [← Fintype.prod_sum (fun i b => χ (θ i * signVal b))]
  have step (x : ℝ) : ∑ b : Fin 2, χ (x * signVal b) = (2 : ℂ) * cos x := by
    rw [Fin.sum_univ_two]
    simp [χ, signVal, Complex.ofReal_cos, Complex.cos]
    ring
  simp [step, prod_mul_distrib]

private lemma χ_four (k : ℤ) : χ (π / 2 * (4 * k)) = 1 := by
  unfold χ
  push_cast
  convert Complex.exp_int_mul_two_pi_mul_I k using 2
  ring

private lemma χ_int (k : ℤ) (hk : 4 ∣ k) :
    ∫ x in Set.Icc (-(π / 4)) (π / 4), χ (x * k) =
      if k = 0 then ((π / 2 : ℝ) : ℂ) else 0 := by
  by_cases h : k = 0
  · simp [h, χ, Real.volume_real_Icc, max_eq_left (by positivity : 0 ≤ π / 2),
      show π / 4 - -(π / 4) = π / 2 by ring]
  rw [ite_eq_right h, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [pi_pos])]
  have hn : (k : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero
  have e : (fun x : ℝ => χ (x * k)) =
      fun x : ℝ => Complex.exp ((k : ℂ) * Complex.I * x) := by
    ext1 x
    unfold χ
    push_cast
    ring_nf
  rw [e, integral_exp_mul_complex hn]
  obtain ⟨l, rfl⟩ := hk
  have he : ((↑(4 * l : ℤ) : ℂ) * Complex.I * ↑(π / 4 : ℝ)) =
      ↑(4 * l : ℤ) * Complex.I * ↑(-(π / 4) : ℝ) + l * (2 * π * Complex.I) := by
    push_cast
    ring
  rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div]

private lemma cube_compact : IsCompact (cube d) :=
  isCompact_univ_pi fun _ => isCompact_Icc

-- The dot products of a new row with the old rows are either all 0 or all 2 modulo 4.
-- The extra character in the wave cancels the second case. In the first case each
-- frequency is a multiple of 4, so integrating over a cube of side π/2 suffices.
private lemma parity (A : Good d m) (hm : 4 ∣ m) (u : Fin d) (y : Row m) :
    2 ∣ dot (A.val u) y ∧ ∀ i, 4 ∣ dot (A.val i) y - dot (A.val u) y := by
  have hm' : (4 : ℤ) ∣ m := by exact_mod_cast hm
  constructor
  · have h : 2 ∣ dot (A.val u) y - m := by
      have he : (m : ℤ) = ∑ _ : Fin m, (1 : ℤ) := by simp
      rw [dot, he, ← sum_sub_distrib]
      apply dvd_sum
      intro j _
      unfold signVal
      split_ifs <;> norm_num
    exact (dvd_sub_left (dvd_trans (by decide : (2 : ℤ) ∣ 4) hm')).mp h
  intro i
  by_cases hi : i = u
  · simp [hi]
  have h := A.property i u hi
  have he : (m : ℤ) = ∑ _ : Fin m, (1 : ℤ) := by simp
  apply (dvd_sub_left hm').mp
  unfold dot
  rw [← add_zero ((_ - _) - (m : ℤ)), ← h, he, ← sum_sub_distrib, ← sum_sub_distrib,
    ← sum_add_distrib]
  apply dvd_sum
  intro j _
  unfold signVal
  split_ifs <;> norm_num

private def wave (v : Fin d → ℤ) (u : Fin d) (θ : Fin d → ℝ) :=
  χ (∑ i, θ i * v i) * (1 + χ (π / 2 * v u))

private lemma wave_integral (v : Fin d → ℤ) (u : Fin d)
    (h : 2 ∣ v u ∧ ∀ i, 4 ∣ v i - v u) :
    ∫ θ in cube d, wave v u θ =
      if ∀ i, v i = 0 then ↑(2 * (π / 2) ^ d : ℝ) else 0 := by
  unfold wave
  rw [integral_mul_const]
  by_cases hu : 4 ∣ v u
  · have hv (i) : 4 ∣ v i := (dvd_sub_left hu).mp (h.2 i)
    simp_rw [χ_sum]
    rw [cube, volume_pi, Measure.restrict_pi_pi,
      integral_fintype_prod_eq_prod (fun i (x : ℝ) => χ (x * v i))]
    simp_rw [fun i => χ_int (v i) (hv i)]
    split_ifs with hz
    · simp [hz, χ, div_eq_mul_inv]
      ring
    · push Not at hz
      obtain ⟨i, hi⟩ := hz
      rw [prod_eq_zero (mem_univ i) (by simp [hi]), zero_mul]
  · have hn : ¬ ∀ i, v i = 0 := fun hv => hu (by simp [hv])
    have he : v u = 4 * (v u / 4) + 2 := by have := h.1; omega
    have hc : χ (π / 2 * v u) = -1 := by
      rw [he, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_ofNat, mul_add,
        χ_add, χ_four, one_mul, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      exact Complex.exp_pi_mul_I
    rw [hc, add_neg_cancel, mul_zero, ite_eq_right hn]

private def freq (A : Mat d m) (y : Row m) (i : Fin d) := dot (A i) y

private def cols (A : Mat d m) (θ : Fin d → ℝ) (j : Fin m) :=
  phase θ (fun i => A i j)

private def kernel (A : Mat d m) (u : Fin d) (θ : Fin d → ℝ) :=
  (∏ j, cos (cols A θ j)) + ∏ j, cos (cols A θ j + π / 2 * signVal (A u j))

private lemma waves (A : Mat d m) (u : Fin d) (θ : Fin d → ℝ) :
    ∑ y : Row m, wave (freq A y) u θ = ↑((2 : ℝ) ^ m * kernel A u θ) := by
  have e (y : Row m) : (∑ i, θ i * freq A y i) = phase (cols A θ) y := by
    simp only [freq, dot, phase, cols, Int.cast_sum, Int.cast_mul, mul_sum, sum_mul, mul_assoc]
    rw [sum_comm]
  have e' (y : Row m) : phase (cols A θ) y + π / 2 * freq A y u =
      phase (fun j => cols A θ j + π / 2 * signVal (A u j)) y := by
    simp only [freq, dot, phase, Int.cast_sum, Int.cast_mul, mul_sum, add_mul, mul_assoc,
      sum_add_distrib]
  simp only [wave, mul_add, mul_one, ← χ_add, e, e', sum_add_distrib, signs, kernel]
  push_cast
  ring

private lemma integral_kernel (A : Good d m) (hm : 4 ∣ m) (u : Fin d) :
    2 ^ m * (∫ θ in cube d, kernel A.val u θ) =
      (Fintype.card { y : Row m // ∀ i, freq A.val y i = 0 } : ℝ) * (2 * (π / 2) ^ d) := by
  apply Complex.ofReal_injective
  rw [← integral_const_mul, ← integral_complex_ofReal]
  simp_rw [← waves]
  rw [integral_finsetSum]
  · simp_rw [fun y => wave_integral (freq A.val y) u (parity A hm u y)]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    simp [Fintype.card_subtype]
  · intro y _
    refine ContinuousOn.integrableOn_compact cube_compact ?_
    unfold wave χ
    fun_prop

-- Split off the first row and count its possible values by integrating the kernel.
private lemma count_step (hm : 4 ∣ m) (u : Fin d) :
    (partialHadamardCount (d + 1) m : ℝ) * (2 * (π / 2) ^ d) ≤
      2 ^ m * ∫ θ in cube d, ∑ A : Good d m, kernel A.val u θ := by
  let rest : Good (d + 1) m → Good d m := fun A =>
    ⟨fun i => A.val i.succ, fun i j h => A.property _ _ (Fin.succ_injective _ |>.ne h)⟩
  let splitRow : Good (d + 1) m → Σ A : Good d m, { y : Row m // ∀ i, freq A.val y i = 0 } :=
    fun A => ⟨rest A, A.val 0, fun i => A.property i.succ 0 (Fin.succ_ne_zero i)⟩
  have hin : Function.Injective splitRow := by
    intro A B h
    apply Subtype.ext
    funext i
    cases i using Fin.cases with
    | zero => exact congrArg (fun z => z.2.val) h
    | succ i => exact congrArg (fun z => z.1.val i) h
  have h := Fintype.card_le_of_injective _ hin
  rw [Fintype.card_sigma] at h
  rw [integral_finsetSum, mul_sum]
  · simp_rw [fun A => integral_kernel A hm u, ← sum_mul]
    gcongr
    exact_mod_cast h
  · intro A _
    refine ContinuousOn.integrableOn_compact cube_compact ?_
    unfold kernel cols phase
    fun_prop

-- A quadratic bound alone would give the leading term. Retain a quartic term by
-- applying the tangent inequality at the half angle.
private lemma cos_quartic {x : ℝ} (hx : |x| ≤ 1) :
    |cos x| ≤ exp (-(x ^ 2 / 2 + x ^ 4 / 16)) := by
  let f := fun t : ℝ => cos t * exp (t ^ 2 / 2 + t ^ 4 / 16)
  have ha : AntitoneOn f (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (by unfold f; fun_prop)
      (by unfold f; fun_prop)
    intro t ht
    rw [interior_Icc] at ht
    have hp : t / 2 < π / 2 := by linarith [ht.2, pi_gt_three]
    have hc := cos_pos_of_mem_Ioo (show t / 2 ∈ Set.Ioo (-(π / 2)) (π / 2) from
      ⟨by linarith [ht.1, pi_pos], hp⟩)
    have hs := le_tan (show 0 ≤ t / 2 by linarith [ht.1]) hp
    rw [tan_eq_sin_div_cos, le_div_iff₀ hc] at hs
    have hl : cos t + t ^ 2 / 4 * cos t ≤ cos (t / 2) ^ 2 := by
      have hsq := pow_le_pow_left₀ (mul_nonneg (by linarith [ht.1]) hc.le) hs 2
      have he : cos t = 2 * cos (t / 2) ^ 2 - 1 := by
        simpa [show 2 * (t / 2) = t by ring] using cos_two_mul (t / 2)
      nlinarith [sin_sq_add_cos_sq (t / 2),
        mul_nonneg (sq_nonneg t) (sq_nonneg (sin (t / 2)))]
    have hl' : cos t * (t + t ^ 3 / 4) ≤ sin t := by
      have he : sin t = 2 * sin (t / 2) * cos (t / 2) := by
        simpa [show 2 * (t / 2) = t by ring] using sin_two_mul (t / 2)
      nlinarith [mul_le_mul_of_nonneg_right hs hc.le, mul_le_mul_of_nonneg_left hl ht.1.le]
    have hd : HasDerivAt (fun t : ℝ => t ^ 2 / 2 + t ^ 4 / 16) (t + t ^ 3 / 4) t := by
      convert (((hasDerivAt_id' t).pow 2).div_const 2).add
        (((hasDerivAt_id' t).pow 4).div_const 16) using 1
      ring
    change deriv (cos * fun x : ℝ => exp (x ^ 2 / 2 + x ^ 4 / 16)) t ≤ 0
    rw [((Real.hasDerivAt_cos t).mul hd.exp).deriv]
    nlinarith [mul_le_mul_of_nonneg_right hl' (exp_pos (t ^ 2 / 2 + t ^ 4 / 16)).le]
  have h := ha (Set.left_mem_Icc.mpr zero_le_one) ⟨abs_nonneg x, hx⟩ (abs_nonneg x)
  rw [abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨
    (by linarith [(abs_le.mp hx).1, pi_gt_three]), (by linarith [(abs_le.mp hx).2, pi_gt_three])⟩),
    exp_neg, ← one_div, le_div_iff₀ (exp_pos _)]
  simpa [f, cos_abs, sq_abs,
    show |x| ^ 4 = x ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, pow_mul]] using h

private lemma gram (A : Good d m) (θ : Fin d → ℝ) :
    ∑ j, cols A.val θ j ^ 2 = m * ∑ i, θ i ^ 2 := by
  have ortho (i k : Fin d) :
      ∑ j, (signVal (A.val i j) : ℝ) * signVal (A.val k j) = if k = i then (m : ℝ) else 0 := by
    split_ifs with h
    · subst k
      have he (j) : (signVal (A.val i j) : ℝ) * signVal (A.val i j) = 1 := by
        unfold signVal
        split <;> norm_num
      simp [he]
    · exact_mod_cast A.property i k (Ne.symm h)
  unfold cols phase
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp_rw [show ∀ j k, θ k * signVal (A.val k j) * (θ i * signVal (A.val i j)) =
    θ i * θ k * ((signVal (A.val i j) : ℝ) * signVal (A.val k j)) by intros; ring,
    ← mul_sum, ortho]
  simp [mul_comm]

-- On the central ball every column phase has absolute value at most one.
-- Completing the square in the squared phase trades the quartic term for a
-- narrower Gaussian, with a cost independent of the phase.
private lemma central (A : Good d m) (θ : Fin d → ℝ)
    (h : d * ∑ i, θ i ^ 2 ≤ 1) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    |∏ j, cos (cols A.val θ j)| ≤ exp (m * (16 * b ^ 2)) *
      ∏ i, exp (-(m / 2 * (1 + b)^2) * θ i ^ 2) := by
  have h1 (j) : |cols A.val θ j| ≤ 1 := by
    have hs := sum_mul_sq_le_sq_mul_sq univ θ (fun i => (signVal (A.val i j) : ℝ))
    have he (i) : (signVal (A.val i j) : ℝ) ^ 2 = 1 := by
      unfold signVal
      split <;> norm_num
    simp only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
    unfold cols phase
    nlinarith [sq_abs (∑ i, θ i * (signVal (A.val i j) : ℝ))]
  rw [abs_prod]
  calc
    _ ≤ ∏ j, exp (16 * b ^ 2 - (1 + b)^2 / 2 * cols A.val θ j ^ 2) := by
      refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ =>
        (cos_quartic (h1 j)).trans (exp_le_exp.mpr ?_)
      nlinarith [sq_nonneg (cols A.val θ j ^ 2 - 16 * b),
        mul_nonneg (sq_nonneg (cols A.val θ j)) (show 0 ≤ 2 * b - b ^ 2 by nlinarith)]
    _ = _ := by
      rw [← Real.exp_sum, ← Real.exp_sum, ← exp_add, sum_sub_distrib, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← mul_sum, gram]
      ring_nf

private lemma sin_multiple (x : ℝ) (k : ℕ) : |sin (k * x)| ≤ k * |sin x| := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, sin_add, add_mul, one_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans ih
    · rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)

private lemma small_factor (a w : ℝ) (ha : |a| ≤ 1) (hw : 1 / 2 ≤ w)
    {R : ℝ} (hR : 1 ≤ R) (h : 1 - w ≤ R * (1 - a ^ 2) / 2) :
    exp (-(R * (1 - a ^ 2))) ≤ w := by
  have ht : 0 ≤ R * (1 - a ^ 2) := by
    have : 0 ≤ R := by linarith
    exact mul_nonneg this (by nlinarith [sq_abs a, abs_nonneg a])
  have he := Real.add_one_le_exp (R * (1 - a ^ 2))
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  nlinarith [mul_le_mul_of_nonneg_right he (by linarith : 0 ≤ w),
    mul_le_mul_of_nonneg_left hw ht]

-- If the sum of the deficits 1 - a² is large, the product is already small.
-- Otherwise we can replace the factors by positive weights at a cost of exp T.
-- We can then sum the weights over all matrices by treating columns independently.
private lemma split_product (a w : Fin m → ℝ) (ha : ∀ j, |a j| ≤ 1)
    (hw : ∀ j, 1 / 2 ≤ w j) {R : ℝ} (hR : 1 ≤ R)
    (h : ∀ j, 1 - w j ≤ R * (1 - a j ^ 2) / 2) (T : ℝ) :
    |∏ j, a j| ≤ exp (-T / (2 * R)) + exp T * ∏ j, w j := by
  have hr : 0 < R := by linarith
  have hp : 0 ≤ ∏ j, w j := prod_nonneg fun j _ => by linarith [hw j]
  rw [abs_prod]
  rcases le_total T (R * ∑ j, (1 - a j ^ 2)) with ht | ht
  · apply le_add_of_le_of_nonneg _ (by positivity)
    calc
      _ ≤ ∏ j, exp (-(1 - a j ^ 2) / 2) := by
        apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
        intro j _
        rw [← sq_le_sq₀ (abs_nonneg _) (exp_pos _).le, sq_abs, sq (exp _), ← exp_add]
        exact le_trans (by linarith : a j ^ 2 ≤ -(1 - a j ^ 2) / 2 + -(1 - a j ^ 2) / 2 + 1)
          (Real.add_one_le_exp _)
      _ ≤ _ := by
        rw [← Real.exp_sum, ← sum_div, sum_neg_distrib, exp_le_exp,
          le_div_iff₀ (by positivity)]
        linarith
  · apply le_add_of_nonneg_of_le (exp_pos _).le
    calc
      _ ≤ ∏ _ : Fin m, (1 : ℝ) := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => ha j
      _ ≤ exp T * ∏ j, exp (-(R * (1 - a j ^ 2))) := by
        rw [Finset.prod_const_one, ← Real.exp_sum, ← exp_add, sum_neg_distrib, ← mul_sum,
          one_le_exp_iff]
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => (exp_pos _).le)
        fun j _ => small_factor _ _ (ha j) (hw j) hR (h j)) (exp_pos _).le

private lemma columns_sum (w : Row d → ℝ) (hw : ∀ x, 0 ≤ w x) :
    (∑ A : Good d m, ∏ j, w (fun i => A.val i j)) ≤ (∑ x, w x) ^ m := by
  let f := fun A : Mat d m => ∏ j, w (fun i => A i j)
  calc
    _ ≤ ∑ A, f A := by
      rw [← Fintype.sum_subtype_add_sum_subtype IsPartialHadamard f]
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ => prod_nonneg fun _ _ => hw _)
    _ = ∑ B : Fin m → Row d, ∏ j, w (B j) := by
      let flip : Mat d m ≃ (Fin m → Row d) :=
        ⟨fun A j i => A i j, fun B i j => B j i, fun _ => rfl, fun _ => rfl⟩
      exact Fintype.sum_equiv flip _ _ (fun _ => rfl)
    _ = _ := by
      rw [← Fintype.prod_sum (fun (_ : Fin m) x => w x)]
      simp

private def tail (d m : ℕ) (R : ℝ) :=
  (partialHadamardCount d m : ℝ) * exp (-(m / 256) / (2 * R)) +
    2 ^ (d * m) * exp (-(m / 256))

private lemma tail_nonneg (d m : ℕ) (R : ℝ) : 0 ≤ tail d m R := by
  unfold tail
  positivity

private lemma average_bound (a w : Row d → ℝ) (ha : ∀ x, |a x| ≤ 1)
    (hw : ∀ x, 1 / 2 ≤ w x) {R : ℝ} (hR : 1 ≤ R)
    (h : ∀ x, 1 - w x ≤ R * (1 - a x ^ 2) / 2)
    (he : ∑ x, w x ≤ 2 ^ d * exp (-(1 / 128))) :
    (∑ A : Good d m, ∏ j, a (fun i => A.val i j)) ≤ tail d m R := by
  let T := (m : ℝ) / 256
  calc
    _ ≤ ∑ A : Good d m, (exp (-T / (2 * R)) + exp T * ∏ j, w (fun i => A.val i j)) := by
      refine sum_le_sum fun A _ => (le_abs_self _).trans ?_
      exact split_product _ _ (fun _ => ha _) (fun _ => hw _) hR (fun _ => h _) T
    _ ≤ (partialHadamardCount d m : ℝ) * exp (-T / (2 * R)) +
        exp T * (2 ^ d * exp (-(1 / 128))) ^ m := by
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left
        ((columns_sum w (fun x => by linarith [hw x])).trans ?_) (exp_pos _).le)
      exact pow_le_pow_left₀ (sum_nonneg fun x _ => by linarith [hw x]) he m
    _ = _ := by
      unfold tail T
      rw [mul_pow, ← pow_mul, ← exp_nat_mul, mul_left_comm (exp _) (2 ^ _), ← exp_add]
      ring_nf

private lemma cosine_sum (θ : Fin d → ℝ) :
    ∑ x : Row d, cos (phase θ x) = (2 : ℝ) ^ d * ∏ i, cos (θ i) := by
  simpa only [χ, Complex.re_sum, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re] using
    congrArg Complex.re (signs θ)

private lemma weight_bound (θ : Fin d → ℝ) (a : Row d → ℝ) (ha : ∀ x, |a x| ≤ 1)
    (hd : 1 ≤ (d : ℝ)) (hp : (∏ i, cos (θ i)) ≤ 16 / 17)
    (h : ∀ x, 1 - cos (phase θ x) ≤ 2 * d * (1 - a x ^ 2)) :
    (∑ A : Good d m, ∏ j, a (fun i => A.val i j)) ≤ tail d m d := by
  apply average_bound a (fun x => (3 + cos (phase θ x)) / 4) ha _ hd
  · intro x
    linarith [h x]
  · rw [← sum_div, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, cosine_sum]
    simp only [Row, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    have h2 : 0 ≤ (2 : ℝ) ^ d := by positivity
    linarith [mul_le_mul_of_nonneg_left hp h2,
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(1 / 128))) h2]
  · intro x
    linarith [neg_one_le_cos (phase θ x)]

-- For squared radius s outside the central ball, choose the first integer dilation
-- that brings the squared radius to at least 1/16. Unless k = 1, minimality also
-- keeps it at most 1/4, so doubling the dilated angles preserves nonnegative cosines.
private lemma scale_choice {s : ℝ} (hd : 1 ≤ (d : ℝ)) (hs : 1 ≤ d * s) :
    ∃ k : ℕ, (k : ℝ) ^ 2 ≤ d ∧ 1 / 16 ≤ (k : ℝ) ^ 2 * s ∧
      (k = 1 ∨ (k : ℝ) ^ 2 * s ≤ 1 / 4) := by
  have hs' : 0 < s := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (d : ℝ)) h]
  have hex : ∃ k : ℕ, 1 / 16 ≤ (k : ℝ) ^ 2 * s :=
    ⟨d, by nlinarith [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (d : ℝ))]⟩
  let k := Nat.find hex
  have hk : 1 / 16 ≤ (k : ℝ) ^ 2 * s := Nat.find_spec hex
  by_cases he : k = 1
  · exact ⟨k, by simpa [he] using hd, hk, Or.inl he⟩
  have hk' : 2 ≤ k := by
    have : k ≠ 0 := by intro hz; norm_num [hz] at hk
    omega
  have hmin := Nat.find_min hex (show k - 1 < k by omega)
  rw [Nat.cast_sub (by omega), Nat.cast_one] at hmin
  have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hk'
  have hu : (k : ℝ) ^ 2 * s ≤ 1 / 4 := by
    nlinarith [mul_le_mul_of_nonneg_right
      (show (k : ℝ) ^ 2 ≤ 4 * (k - 1 : ℝ) ^ 2 by nlinarith) hs'.le]
  exact ⟨k, le_of_mul_le_mul_right (by linarith) hs', hk, Or.inr hu⟩

private lemma outer (θ : Fin d → ℝ) (hθ : θ ∈ cube d) (hd : 1 ≤ (d : ℝ))
    (hs : 1 ≤ d * ∑ i, θ i ^ 2) :
    (∑ A : Good d m, ∏ j, cos (cols A.val θ j)) ≤ tail d m d := by
  obtain ⟨k, hk, hl, hu⟩ := scale_choice hd hs
  have hr (i) : |(k : ℝ) * θ i| ≤ π / 4 := by
    rcases hu with h | h
    · simpa [h] using (abs_le.mpr (hθ i (Set.mem_univ i)) : |θ i| ≤ π / 4)
    have hi := mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun i => θ i ^ 2) (fun i _ => sq_nonneg _) (mem_univ i))
      (sq_nonneg (k : ℝ))
    nlinarith [sq_abs ((k : ℝ) * θ i), pi_gt_three]
  apply weight_bound (fun i => 2 * (k * θ i)) (fun x => cos (phase θ x))
    (fun _ => abs_cos_le_one _) hd
  · calc
      _ ≤ ∏ i, exp (-((k : ℝ) * θ i) ^ 2) := by
        apply Finset.prod_le_prod₀
        · intro i _
          exact cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.mp (hr i)).1],
            by linarith [(abs_le.mp (hr i)).2]⟩
        intro i _
        have hc := cos_quartic (show |(k : ℝ) * θ i| ≤ 1 by linarith [hr i, pi_lt_four])
        rw [cos_two_mul]
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hc 2
        rw [sq_abs, sq (exp _), ← exp_add] at hsq
        have hb := abs_cos_le_one ((k : ℝ) * θ i)
        refine le_trans ?_ (hsq.trans (exp_le_exp.mpr ?_))
        · nlinarith [sq_abs (cos ((k : ℝ) * θ i)), abs_nonneg (cos ((k : ℝ) * θ i))]
        · nlinarith [sq_nonneg (((k : ℝ) * θ i) ^ 2)]
      _ ≤ 16 / 17 := by
        rw [← Real.exp_sum, sum_neg_distrib, Real.exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
        simp_rw [mul_pow, ← mul_sum]
        linarith [Real.add_one_le_exp ((k : ℝ) ^ 2 * ∑ i, θ i ^ 2)]
  · intro x
    have he : phase (fun i => 2 * (k * θ i)) x = 2 * (k * phase θ x) := by
      simp only [phase, mul_sum, mul_assoc]
    rw [he, cos_two_mul]
    have ha := pow_le_pow_left₀ (abs_nonneg _) (sin_multiple (phase θ x) k) 2
    rw [sq_abs, mul_pow, sq_abs] at ha
    nlinarith [sin_sq_add_cos_sq (k * phase θ x),
      mul_le_mul_of_nonneg_right hk (sq_nonneg (sin (phase θ x))),
      congrArg (fun z : ℝ => (d : ℝ) * z) (sin_sq_add_cos_sq (phase θ x))]

-- The shift reverses the sign of one cosine in the average over sign columns.
-- This bounds the shifted product on the whole cube, including the central ball.
private lemma shifted (θ : Fin d → ℝ) (hθ : θ ∈ cube d) (u : Fin d)
    (hd : 1 ≤ (d : ℝ)) :
    (∑ A : Good d m, ∏ j, cos (cols A.val θ j + π / 2 * signVal (A.val u j))) ≤
      tail d m d := by
  let φ := fun i => 2 * θ i + if i = u then π else 0
  apply weight_bound φ (fun x => cos (phase θ x + π / 2 * signVal (x u)))
    (fun _ => abs_cos_le_one _) hd
  · have he : φ u = 2 * θ u + π := by simp [φ]
    have hc (i) : 0 ≤ cos (2 * θ i) := by
      have hi := hθ i (Set.mem_univ i)
      exact cos_nonneg_of_mem_Icc ⟨by linarith [hi.1], by linarith [hi.2]⟩
    rw [← mul_prod_erase _ _ (mem_univ u), he, cos_add_pi]
    refine le_trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hc u))
      (prod_nonneg fun i hi => ?_)) (by norm_num)
    simpa [φ, (mem_erase.mp hi).1] using hc i
  · intro x
    have he : phase φ x = 2 * (phase θ x + π / 2 * signVal (x u)) := by
      simp [phase, φ, add_mul, sum_add_distrib, ite_mul, mul_assoc, ← mul_sum]
      ring
    rw [he, cos_two_mul]
    have hh (y : ℝ) : 0 ≤ 1 - cos y ^ 2 := by nlinarith [sin_sq_add_cos_sq y, sq_nonneg (sin y)]
    linarith [mul_le_mul_of_nonneg_right hd (hh (phase θ x + π / 2 * signVal (x u)))]

private def gauss (m : ℕ) := √(π / (m / 2))

private lemma gaussian_cube {a : ℝ} (ha : 0 < a) :
    (∫ θ in cube d, ∏ i, exp (-a * θ i ^ 2)) ≤ √(π / a) ^ d := by
  rw [cube, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun (_ : Fin d) (x : ℝ) => exp (-a * x ^ 2)),
    prod_const, card_univ, Fintype.card_fin]
  refine pow_le_pow_left₀ (integral_nonneg fun _ => (exp_pos _).le) ?_ d
  rw [← integral_gaussian]
  exact setIntegral_le_integral (integrable_exp_neg_mul_sq ha)
    (.of_forall fun _ => (exp_pos _).le)

private lemma cube_const (d : ℕ) (c : ℝ) :
    (∫ _ in cube d, c) = (π / 2) ^ d * c := by
  have he : ∫ _ in cube d, (1 : ℝ) = (π / 2) ^ d := by
    rw [show (fun _ : Fin d → ℝ => (1 : ℝ)) = fun _ => ∏ _ : Fin d, (1 : ℝ) by simp,
      cube, volume_pi, Measure.restrict_pi_pi,
      integral_fintype_prod_eq_prod (fun (_ : Fin d) (_ : ℝ) => (1 : ℝ))]
    simp [Real.volume_real_Icc, show π / 4 - -(π / 4) = π / 2 by ring,
      max_eq_left (by positivity : 0 ≤ π / 2), div_pow]
  rw [← he, ← integral_mul_const]
  simp

private lemma integral_estimate (hm : 0 < m) (u : Fin d) (hd : 1 ≤ (d : ℝ))
    {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    (∫ θ in cube d, ∑ A : Good d m, kernel A.val u θ) ≤
      (partialHadamardCount d m : ℝ) * exp (m * (16 * b ^ 2)) * (gauss m / (1 + b)) ^ d +
        (π / 2) ^ d * (2 * tail d m d) := by
  let a := (m : ℝ) / 2 * (1 + b) ^ 2
  let C := (partialHadamardCount d m : ℝ) * exp (m * (16 * b ^ 2))
  have ha : 0 < a := by unfold a; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have hi : IntegrableOn (fun θ : Fin d → ℝ => C * ∏ i, exp (-a * θ i ^ 2)) (cube d) :=
    ContinuousOn.integrableOn_compact cube_compact (by fun_prop)
  have ht : IntegrableOn (fun _ : Fin d → ℝ => 2 * tail d m d) (cube d) :=
    ContinuousOn.integrableOn_compact cube_compact continuousOn_const
  calc
    _ ≤ ∫ θ in cube d, (C * ∏ i, exp (-a * θ i ^ 2)) + 2 * tail d m d := by
      apply setIntegral_mono_on _ (hi.add ht) cube_compact.measurableSet
      · intro θ hθ
        simp only [kernel, sum_add_distrib, two_mul, Pi.add_apply]
        rw [← add_assoc]
        refine add_le_add ?_ (shifted θ hθ u hd)
        rcases le_total (d * ∑ i, θ i ^ 2) 1 with h | h
        · apply le_add_of_le_of_nonneg _ (tail_nonneg _ _ _)
          refine (sum_le_sum fun A _ => (le_abs_self _).trans (central A θ h hb hb')).trans_eq ?_
          rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]
          rfl
        · exact le_add_of_nonneg_of_le (by positivity) (outer θ hθ hd h)
      · refine ContinuousOn.integrableOn_compact cube_compact ?_
        unfold kernel cols phase
        fun_prop
    _ ≤ _ := by
      rw [integral_add hi ht, integral_const_mul, cube_const]
      have he : gauss m / (1 + b) = √(π / a) := by
        unfold a gauss
        rw [div_mul_eq_div_div π, Real.sqrt_div (by positivity : 0 ≤ π / (m / 2)),
          Real.sqrt_sq (by positivity)]
      rw [he]
      exact add_le_add (mul_le_mul_of_nonneg_left (gaussian_cube ha) hC) le_rfl

variable {t n : ℕ}

private def factor (t : ℕ) := 4 * (8 * π * t) ^ (-(1 / 2) : ℝ)

private lemma gauss_eq (ht : 0 < t) :
    gauss (4 * t) = π / 2 * factor t := by
  unfold gauss factor
  rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
  push_cast
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity), mul_pow, mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
  field_simp
  ring

private lemma lead_step (ht : 0 < t) (hd : 1 ≤ d) :
    leadingTerm (d + 1) t * 2 = (2 : ℝ) ^ (4 * t) * leadingTerm d t * factor t ^ d := by
  have hpow : (2 : ℝ) ^ (4 * (d + 1) * t + (d + 1 - 1) ^ 2) * 2 =
      2 ^ (4 * t) * 2 ^ (4 * d * t + (d - 1) ^ 2) * 4 ^ d := by
    rw [← pow_succ, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    ring
  unfold leadingTerm factor
  rw [mul_right_comm _ _ (2 : ℝ), hpow, mul_pow (4 : ℝ), ← Real.rpow_mul_natCast
    (by positivity : 0 ≤ 8 * π * (t : ℝ))]
  have e : -((↑(d + 1) * (↑(d + 1) - 1) : ℝ) / 4) =
      -((d * (d - 1) : ℝ) / 4) + -(1 / 2) * (d : ℝ) := by
    push_cast
    ring
  rw [e, Real.rpow_add (by positivity)]
  ring

private def ratio (d t : ℕ) :=
  (partialHadamardCount d (4 * t) : ℝ) / leadingTerm d t

private lemma ratio_step (ht : 0 < t) (hd : 1 ≤ d) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    ratio (d + 1) t ≤ ratio d t * (exp (↑(4 * t : ℕ) * (16 * b ^ 2)) / (1 + b) ^ d) +
      2 * tail d (4 * t) d / (leadingTerm d t * factor t ^ d) := by
  let u : Fin d := ⟨0, hd⟩
  have h := (count_step (dvd_mul_right 4 t) u).trans
    (mul_le_mul_of_nonneg_left
      (integral_estimate (by positivity) u (by exact_mod_cast hd) hb hb') (by positivity))
  rw [gauss_eq ht, div_pow (_ * _) (1 + b), mul_pow (π / 2)] at h
  have hf : 0 < factor t := by unfold factor; positivity
  have hl := leadingTerm_pos (n := d) ht
  have hl' := leadingTerm_pos (n := d + 1) ht
  apply le_of_mul_le_mul_right _ (show 0 < leadingTerm (d + 1) t * 2 * (π / 2) ^ d by positivity)
  rw [mul_assoc _ (2 : ℝ), ← mul_assoc (ratio (d + 1) t), ratio, div_mul_cancel₀ _ hl'.ne',
    ← mul_assoc (leadingTerm (d + 1) t), lead_step ht hd, ratio]
  refine h.trans_eq ?_
  field_simp

private def loss (n : ℕ) : ℝ := 1 / (8192 * n)

private lemma loss_bounds (hn : 1 ≤ (n : ℝ)) : 0 < loss n ∧ loss n ≤ 1 / 8192 := by
  unfold loss
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

-- At width 4n³ and with at least n rows, the Gaussian integral gains a factor
-- (1 + b)⁻ᵈ. Taking b = 1/(256n²) leaves a loss of order 1/n even after paying
-- the exponential cost from completing the square.
private lemma main_loss (hn : 1 ≤ (n : ℝ)) (hl : (n : ℝ) ≤ d) :
    let b := 1 / (256 * (n : ℝ) ^ 2)
    exp (↑(4 * n ^ 3 : ℕ) * (16 * b ^ 2)) / (1 + b) ^ d ≤ 1 - 8 * loss n := by
  intro b
  have hn' : 0 < (n : ℝ) := by linarith
  obtain ⟨hp, hq⟩ := loss_bounds hn
  have hb : 0 ≤ b := by unfold b; positivity
  have he : ↑(4 * n ^ 3 : ℕ) * (16 * b ^ 2) = 8 * loss n := by
    unfold loss b
    push_cast
    field_simp
    ring
  have he' : exp (8 * loss n) ≤ 1 + 16 * loss n := by
    apply (Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith)).trans
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hd : 1 + 32 * loss n ≤ (1 + b) ^ d := by
    refine le_trans ?_ (one_add_mul_le_pow (show -2 ≤ b by linarith) d)
    have hx : 32 * loss n = n * b := by
      unfold loss b
      field_simp
      ring
    rw [hx]
    gcongr
  rw [he, div_le_iff₀ (by positivity)]
  refine he'.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hd (by linarith)))
  nlinarith

private lemma factor_lower (ht : 0 < t) {x : ℝ} (hx : 0 ≤ x) (h : 8 * π * t ≤ exp x) :
    exp (-(d * x)) ≤ factor t ^ d := by
  rw [← mul_neg, exp_nat_mul]
  refine pow_le_pow_left₀ (exp_pos _).le ?_ d
  rw [factor, Real.rpow_def_of_pos (by positivity)]
  have hl := (Real.log_le_iff_le_exp (by positivity)).mpr h
  exact (exp_le_exp.mpr (by linarith : -x ≤ log (8 * π * t) * -(1 / 2))).trans
    (le_mul_of_one_le_left (exp_pos _).le (by norm_num))

private lemma leading_lower (ht : 0 < t) (hd : 1 ≤ (d : ℝ)) {x : ℝ}
    (hx : 0 ≤ x) (h : 8 * π * t ≤ exp x) :
    (2 : ℝ) ^ (d * (4 * t)) * exp (-(d ^ 2 * x)) ≤ leadingTerm d t := by
  rw [leadingTerm, Real.rpow_def_of_pos (by positivity)]
  apply mul_le_mul _ _ (exp_pos _).le (by positivity)
  · apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    rw [show d * (4 * t) = 4 * d * t by ring]
    exact Nat.le_add_right _ _
  · rw [exp_le_exp]
    have hl := (Real.log_le_iff_le_exp (by positivity)).mpr h
    have hd' : 0 ≤ (d : ℝ) * (d - 1) := mul_nonneg (by positivity) (by linarith)
    linarith [mul_le_mul_of_nonneg_right hl hd',
      mul_le_mul_of_nonneg_right (show (d : ℝ) * (d - 1) ≤ 4 * (d : ℝ) ^ 2 by nlinarith) hx]

private lemma decay {y x z : ℝ} (hn : 0 < n) (h : 8192 * (n : ℝ) ≤ exp x)
    (hy : y + x ≤ z) : exp (-z) ≤ loss n * exp (-y) := by
  calc
    _ ≤ exp (-x) * exp (-y) := by rw [← exp_add, exp_le_exp]; linarith
    _ ≤ _ := by
      rw [exp_neg, ← one_div]
      exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) h) (exp_pos _).le

private lemma decay_rates {r s : ℝ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hu : s ≤ 2 * r) :
    let x := r / 10000
    s * x + x ≤ 4 * r ^ 3 / 256 / (2 * s) ∧
      s ^ 2 * x + s * x + x ≤ 4 * r ^ 3 / 256 := by
  intro x
  have hx : 0 ≤ x := by unfold x; positivity
  have h1 : s * x + x ≤ 3 * r * x := by nlinarith
  have h2 : s ^ 2 ≤ (2 * r) ^ 2 := by gcongr
  constructor
  · rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ 3 * r * x * (2 * (2 * r)) := by gcongr
      _ ≤ _ := by unfold x; linarith [show 0 ≤ r ^ 3 by positivity]
  · calc
      _ ≤ (2 * r) ^ 2 * x + 3 * r * x := by
        linarith [mul_le_mul_of_nonneg_right h2 hx]
      _ ≤ _ := by
        unfold x
        linarith [mul_le_mul_of_nonneg_right hr (sq_nonneg r), show 0 ≤ r ^ 3 by positivity]

-- The first error is relative to the current count and only needs to absorb the
-- Gaussian normalization for one row. The second is relative to all sign matrices
-- and has faster decay, enough to absorb the normalization for all rows.
private lemma tail_control (hn : 0 < n) (hl : n ≤ d) (hu : d ≤ 2 * n)
    (he : 8192 * (n : ℝ) ≤ exp (n / 10000))
    (hg : 8 * π * ↑(n ^ 3 : ℕ) ≤ exp (n / 10000)) :
    2 * tail d (4 * n ^ 3) d / (leadingTerm d (n ^ 3) * factor (n ^ 3) ^ d) ≤
      ratio d (n ^ 3) * (2 * loss n) + 2 * loss n := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hd : 1 ≤ (d : ℝ) := hn'.trans (by exact_mod_cast hl)
  have ht : 0 < n ^ 3 := by positivity
  have hx : 0 ≤ (n : ℝ) / 10000 := by positivity
  have hf := factor_lower (d := d) ht hx hg
  have hb := leading_lower ht hd hx hg
  have hL := leadingTerm_pos (n := d) ht
  have hF : 0 < factor (n ^ 3) := by unfold factor; positivity
  obtain ⟨h₁, h₂⟩ := decay_rates hn' hd (by exact_mod_cast hu)
  have ha : exp (-(↑(4 * n ^ 3 : ℕ) / 256) / (2 * d)) ≤ loss n * factor (n ^ 3) ^ d := by
    rw [neg_div]
    push_cast
    exact (decay hn he h₁).trans (mul_le_mul_of_nonneg_left hf (loss_bounds hn').1.le)
  have hc : 2 ^ (d * (4 * n ^ 3)) * exp (-(↑(4 * n ^ 3 : ℕ) / 256)) ≤
      loss n * leadingTerm d (n ^ 3) * factor (n ^ 3) ^ d := by
    have h := decay hn he h₂
    rw [neg_add, exp_add] at h
    push_cast
    calc
      _ ≤ 2 ^ (d * (4 * n ^ 3)) * (loss n *
          (exp (-(d ^ 2 * ((n : ℝ) / 10000))) * exp (-(d * ((n : ℝ) / 10000))))) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = loss n * (2 ^ (d * (4 * n ^ 3)) * exp (-(d ^ 2 * ((n : ℝ) / 10000)))) *
          exp (-(d * ((n : ℝ) / 10000))) := by ring
      _ ≤ _ := by have := (loss_bounds hn').1; gcongr
  rw [div_le_iff₀ (by positivity), tail, ratio]
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)) hc) (by norm_num)) ?_
  apply le_of_eq
  field_simp

private lemma contraction (hn : 0 < n) (hl : n ≤ d) (hu : d ≤ 2 * n)
    (he : 8192 * (n : ℝ) ≤ exp (n / 10000))
    (hg : 8 * π * ↑(n ^ 3 : ℕ) ≤ exp (n / 10000)) :
    ratio (d + 1) (n ^ 3) ≤ ratio d (n ^ 3) * (1 - 6 * loss n) + 2 * loss n := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hr : 0 ≤ ratio d (n ^ 3) :=
    div_nonneg (Nat.cast_nonneg _) (leadingTerm_pos (by positivity)).le
  have hb : 1 / (256 * (n : ℝ) ^ 2) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine (ratio_step (by positivity) (hn.trans_le hl) (by positivity) hb).trans ?_
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left
    (main_loss hn' (by exact_mod_cast hl : (n : ℝ) ≤ d)) hr) (tail_control hn hl hu he hg)) ?_
  exact le_of_eq (by ring)

private lemma large_width (h : 8192 * (40000 : ℝ) ^ 4 ≤ n) :
    8192 * (n : ℝ) ≤ exp (n / 10000) ∧
      8 * π * ↑(n ^ 3 : ℕ) ≤ exp (n / 10000) := by
  have hn : 1 ≤ (n : ℝ) := by linarith
  have he : 8192 * (n : ℝ) ^ 3 ≤ exp (n / 10000) := by
    calc
      _ ≤ ((n : ℝ) / 40000) ^ 4 := by
        linarith [mul_le_mul_of_nonneg_right h (show 0 ≤ (n : ℝ) ^ 3 by positivity)]
      _ ≤ exp (n / 40000) ^ 4 := by
        gcongr
        linarith [Real.add_one_le_exp ((n : ℝ) / 40000)]
      _ = _ := by rw [← exp_nat_mul]; push_cast; ring_nf
  constructor
  · exact le_trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hn (by decide)) (by norm_num)) he
  · rw [Nat.cast_pow]
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith [pi_lt_four]) (by positivity)) he

-- Compare the ratios with a line of slope -loss n for n successive row additions.
-- Its total drop is 1/8192, independent of n.
private lemma doubling (h : 8192 * (40000 : ℝ) ^ 4 ≤ n)
    (hstart : ratio n (n ^ 3) ≤ 1 + 1 / 16384) :
    ratio (2 * n) (n ^ 3) ≤ 1 - 1 / 16384 := by
  have hn : 1 ≤ (n : ℝ) := by linarith
  have hn' : 0 < n := by exact_mod_cast hn
  obtain ⟨hp, hq⟩ := loss_bounds hn
  obtain ⟨he, hg⟩ := large_width h
  have hl : (n : ℝ) * loss n = 1 / 8192 := by
    unfold loss
    field_simp
  have bound (j : ℕ) (hj : j ≤ n) :
      ratio (n + j) (n ^ 3) ≤ 1 + 1 / 16384 - j * loss n := by
    induction j with
    | zero => simpa using hstart
    | succ j ih =>
      have hj' : (j : ℝ) * loss n ≤ 1 / 8192 := by
        rw [← hl]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_succ_le hj) hp.le
      refine (contraction (d := n + j) hn' (by omega) (by omega) he hg).trans ?_
      refine (add_le_add (mul_le_mul_of_nonneg_right (ih (by omega))
        (by linarith : 0 ≤ 1 - 6 * loss n)) le_rfl).trans ?_
      rw [Nat.cast_succ]
      nlinarith [mul_le_mul_of_nonneg_right hj' hp.le]
  rw [two_mul]
  linarith [bound n le_rfl]

private lemma cubic_limit {α : ℝ} (ha : α < 3) (had : IsLeadingAdmissible α)
    (c : ℕ) (hc : 0 < c) :
    Tendsto (fun k : ℕ => ratio (c * (k + 2)) ((k + 2) ^ 3)) atTop (𝓝 1) := by
  apply had (fun k => c * (k + 2)) (fun k => (k + 2) ^ 3)
  · intro k
    exact le_trans (by omega : 2 ≤ k + 2) (Nat.le_mul_of_pos_left _ hc)
  have ht : Tendsto (fun k : ℕ => (↑(k + 2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  refine (((tendsto_rpow_atTop (sub_pos.mpr ha)).comp ht).atTop_div_const
    (show 0 < (c : ℝ) ^ α by positivity)).congr' (.of_forall fun k => ?_)
  simp only [Function.comp_apply, Nat.cast_pow, Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  rw [Real.rpow_sub (by positivity), Real.rpow_ofNat, ← div_mul_eq_div_div,
    mul_comm _ ((c : ℝ) ^ α)]

end

/-- **No exponent below 3 is admissible for the partial Hadamard leading term.** Let $N_{n,m}$ be
the number of $n \times m$ partial Hadamard matrices and let
$A_{n,4t} = 2^{4nt + (n-1)^2} (8\pi t)^{-n(n-1)/4}$ be the de Launey–Levin leading term. Then for
every real number $\alpha < 3$ there are sequences $(n_k)$ and $(t_k)$ of natural numbers with
$n_k \ge 2$ for every $k$ and $t_k / n_k^{\alpha} \to \infty$ as $k \to \infty$ along which the
ratio $N_{n_k, 4t_k} / A_{n_k, 4t_k}$ does not tend to $1$.

Source: Davis (2026), same paper: a nonvanishing correction at
`t = Θ n³` for large fixed `Θ` blocks every smaller exponent for the
leading term alone. Known literature result (preprint); its proof is
not supplied here. -/
public theorem davisCubicSharp_wanted :
    ∀ α : ℝ, α < 3 → ¬ IsLeadingAdmissible α
    := by
  intro α ha had
  have h₁ := (cubic_limit ha had 1 (by decide)).eventually
    (gt_mem_nhds (show (1 : ℝ) < 1 + 1 / 16384 by norm_num))
  have h₂ := (cubic_limit ha had 2 (by decide)).eventually
    (lt_mem_nhds (show (1 : ℝ) - 1 / 16384 < 1 by norm_num))
  have h₃ := (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)).eventually
    (eventually_ge_atTop (8192 * (40000 : ℝ) ^ 4))
  obtain ⟨k, hk, hk', hk''⟩ := (h₁.and (h₂.and h₃)).exists
  rw [one_mul] at hk
  exact (not_lt_of_ge (doubling (n := k + 2) hk'' hk.le)) hk'

end MathlibExt.Combinatorics.PartialHadamardWanted
