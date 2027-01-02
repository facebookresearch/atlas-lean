/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.CohnElkiesMagicFunctionDimTwentyFour.Internal.ImaginaryAxis
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# The modular inequality on the imaginary axis

Let `F` be the value of the polynomial `numF` at `E₂`, `E₄` and `E₆`, and let `G` be the value of
the polynomial `numG` at the two forms `formV` and `formW` of level two. At the points `i t` with
`t > 0`, the quotient `F / G` is antitone in `t` (`antitoneOn_ratio`), and `F ≤ (432 / π²) G`
(`numF_le_numG`).

The inequality is due to H. Cohn, A. Kumar, S. D. Miller, D. Radchenko and M. Viazovska, The sphere
packing problem in dimension 24, Ann. of Math. (2) 185 (2017), arXiv:1603.06518, and is formalized
here.
-/

open Filter ModularForm Set
open scoped ArithmeticFunction.sigma Topology Real

namespace MathlibExt.Analysis.CohnElkiesMagicFunctionDimTwentyFour.Internal

@[expose] public section

variable {R : Type*} [CommRing R]

-- The polynomial `49 e² p³ - 25 e² q² - 48 e p² q - 25 p⁴ + 49 p q²`, which the kernels use at
-- `E₂`, `E₄` and `E₆`.
def numF (e p q : R) : R :=
  49 * e ^ 2 * p ^ 3 - 25 * e ^ 2 * q ^ 2 - 48 * e * p ^ 2 * q - 25 * p ^ 4 + 49 * p * q ^ 2

-- The derivative of `numF` in its first variable.
def numA (e p q : R) : R := 2 * (49 * p ^ 3 - 25 * q ^ 2) * e - 48 * p ^ 2 * q

-- The coefficient of `e²` in `numF e p q`.
def numB (p q : R) : R := 49 * p ^ 3 - 25 * q ^ 2

-- The polynomial `v⁵ (2 v² + 7 v w + 7 w²)`, which the kernels use at the two forms of level two.
def numG (v w : R) : R := v ^ 5 * (2 * v ^ 2 + 7 * v * w + 7 * w ^ 2)

end

public section

variable {t : ℝ}

/-! ### An auxiliary quasimodular form is positive -/

private lemma mul_sigma_three_le (n : ℕ) : (n * σ 3 n : ℝ) ≤ σ 5 n := by
  have h1 : ∑ d ∈ n.divisors, (((n / d : ℕ) : ℝ) ^ 5 - n * ((n / d : ℕ) : ℝ) ^ 3) =
      ∑ d ∈ n.divisors, ((d : ℝ) ^ 5 - n * (d : ℝ) ^ 3) :=
    Nat.sum_div_divisors n fun d ↦ (d : ℝ) ^ 5 - n * (d : ℝ) ^ 3
  have h2 : 0 ≤ ∑ d ∈ n.divisors, (((d : ℝ) ^ 5 - n * (d : ℝ) ^ 3) +
      (((n / d : ℕ) : ℝ) ^ 5 - n * ((n / d : ℕ) : ℝ) ^ 3)) := by
    refine Finset.sum_nonneg fun d hd ↦ ?_
    have hn : (n : ℝ) = d * (n / d : ℕ) := by
      exact_mod_cast (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)).symm
    have he : (0 : ℝ) ≤ (n / d : ℕ) := Nat.cast_nonneg _
    generalize ((n / d : ℕ) : ℝ) = e at hn he ⊢
    have h3 : (d : ℝ) ^ 5 - n * d ^ 3 + (e ^ 5 - n * e ^ 3) =
        (d - e) ^ 2 * ((d + e) * (d ^ 2 + e ^ 2)) := by rw [hn]; ring
    rw [h3]
    positivity
  rw [Finset.sum_add_distrib, h1, Finset.sum_sub_distrib, ← Finset.mul_sum] at h2
  simp only [ArithmeticFunction.sigma_apply]
  push_cast
  linarith

private lemma hasSum_of_hasDerivAt {a : ℕ → ℝ} {f : ℝ → ℝ}
    (hf : ∀ t, 0 < t → HasSum (fun m ↦ a m * (rexp (-(π * t)) ^ 2) ^ m) (f t)) (ht : 0 < t) {d : ℝ}
    (hd : HasDerivAt f (-(2 * π * d)) t) :
    HasSum (fun m : ℕ ↦ m * a m * (rexp (-(π * t)) ^ 2) ^ m) d := by
  have hpow : ∀ y : ℝ, rexp (-(π * y)) ^ 2 = rexp (-(2 * π * y)) := fun y ↦ by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  simp only [hpow] at hf ⊢
  -- a summable bound for the derivatives near `t`
  set r : ℝ := rexp (-(2 * π * (t / 4))) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    rw [hr, Real.exp_lt_one_iff, neg_lt_zero]
    positivity
  obtain ⟨C, hC⟩ := (tendsto_self_mul_const_pow_of_lt_one hr0.le hr1).bddAbove_range
  have hu : Summable fun m : ℕ ↦ 2 * π * (C * ‖a m * r ^ m‖) :=
    ((hf (t / 4) (by positivity)).summable.norm.mul_left C).mul_left (2 * π)
  have hle : ∀ (m : ℕ) (y : ℝ), y ∈ Ioi (t / 2) →
      ‖-(2 * π * (m * a m * rexp (-(2 * π * y)) ^ m))‖ ≤ 2 * π * (C * ‖a m * r ^ m‖) := by
    intro m y hy
    have h1 : rexp (-(2 * π * y)) ^ m ≤ r ^ m * r ^ m := by
      rw [← mul_pow, hr, ← Real.exp_add]
      refine pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_) m
      have : t / 2 < y := hy
      nlinarith [Real.pi_pos]
    have h2 : (m : ℝ) * r ^ m ≤ C := hC ⟨m, rfl⟩
    have e1 : ‖a m * r ^ m‖ = ‖a m‖ * r ^ m := by
      rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ r ^ m)]
    have e2 : ‖m * a m * rexp (-(2 * π * y)) ^ m‖ = m * ‖a m‖ * rexp (-(2 * π * y)) ^ m := by
      rw [norm_mul, norm_mul, Real.norm_natCast,
        Real.norm_of_nonneg (by positivity : 0 ≤ rexp (-(2 * π * y)) ^ m)]
    rw [norm_neg, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * π), e1, e2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc (m : ℝ) * ‖a m‖ * rexp (-(2 * π * y)) ^ m ≤ m * ‖a m‖ * (r ^ m * r ^ m) := by gcongr
      _ = m * r ^ m * (‖a m‖ * r ^ m) := by ring
      _ ≤ _ := by gcongr
  have hmem : t ∈ Ioi (t / 2) := by rw [mem_Ioi]; linarith
  have h1 := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi isPreconnected_Ioi
    (g := fun m y ↦ a m * rexp (-(2 * π * y)) ^ m) (fun m y _ ↦ ?_) hle hmem
    (hf t ht).summable hmem
  · have h2 : -(2 * π * d) = ∑' m : ℕ, -(2 * π * (m * a m * rexp (-(2 * π * t)) ^ m)) := by
      refine hd.unique (h1.congr_of_eventuallyEq ?_)
      filter_upwards [lt_mem_nhds ht] with y hy
      exact (hf y hy).tsum_eq.symm
    have h3 : Summable fun m : ℕ ↦ -(2 * π * (m * a m * rexp (-(2 * π * t)) ^ m)) :=
      Summable.of_norm_bounded hu fun m ↦ hle m t hmem
    have h4 := (h3.hasSum.mul_left (-(2 * π)⁻¹))
    rw [← h2] at h4
    have hπ := Real.pi_ne_zero
    convert h4 using 1
    · funext m; field_simp
    · field_simp
  · have h2 : HasDerivAt (fun y : ℝ ↦ rexp (-(2 * π * y))) (rexp (-(2 * π * y)) * -(2 * π)) y := by
      simpa using (((hasDerivAt_id y).const_mul (2 * π)).neg).exp
    refine ((h2.pow m).const_mul (a m)).congr_deriv ?_
    rcases m with _ | m
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]; ring

private lemma hasSum_axis {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) {c : ℝ}
    (hc : -(2 * k / bernoulli k : ℂ) = c) (ht : 0 < t) {y : ℝ} (hy : E hk (axisPoint t) = y) :
    HasSum (fun m : ℕ ↦ (if m = 0 then 1 else c * (σ (k - 1) m : ℝ)) *
      (rexp (-(π * t)) ^ 2) ^ m) y := by
  have h := hasSum_E hk hk2 (qParam_axisPoint ht)
  rw [hc, hy] at h
  refine Complex.hasSum_ofReal.mp (h.congr_fun fun m ↦ ?_)
  split_ifs <;> push_cast <;> rfl

private lemma hasSum_axP (ht : 0 < t) : HasSum (fun m : ℕ ↦
    (if m = 0 then 1 else 240 * (σ 3 m : ℝ)) * (rexp (-(π * t)) ^ 2) ^ m) (axP t) :=
  hasSum_axis (by norm_num) ⟨2, rfl⟩
    (by norm_num [show bernoulli 4 = -1 / 30 by decide +kernel]) ht (E4_axisPoint ht)

private lemma hasSum_axQ (ht : 0 < t) : HasSum (fun m : ℕ ↦
    (if m = 0 then 1 else -504 * (σ 5 m : ℝ)) * (rexp (-(π * t)) ^ 2) ^ m) (axQ t) :=
  hasSum_axis (by norm_num) ⟨3, rfl⟩
    (by norm_num [show bernoulli 6 = 1 / 42 by decide +kernel]) ht (E6_axisPoint ht)

private lemma extremal_nonneg (ht : 0 < t) :
    0 ≤ 5 * axP t ^ 2 + 2 * axE t * axQ t - 7 * axE t ^ 2 * axP t := by
  set J : ℝ → ℝ := fun t ↦ -(252 / 5) * ((axE t * axP t - axQ t) / 3) - 24 * axQ t with hJ
  have hs : ∀ t, 0 < t → HasSum (fun m : ℕ ↦ (if m = 0 then -24 else
      12096 * ((σ 5 m : ℝ) - m * σ 3 m)) * (rexp (-(π * t)) ^ 2) ^ m) (J t) := fun t ht ↦ by
    refine (((hasSum_of_hasDerivAt (fun t ↦ hasSum_axP) ht (hasDerivAt_axP ht)).mul_left
      (-(252 / 5))).sub ((hasSum_axQ ht).mul_left 24)).congr_fun fun m ↦ ?_
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · simp only [hm, ite_false]
      ring
  have hanti : AntitoneOn J (Ioi 0) := fun x hx y hy hxy ↦ by
    refine hasSum_le (fun m ↦ ?_) (hs y hy) (hs x hx)
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · simp only [hm, ite_false]
      have h1 := mul_sigma_three_le m
      gcongr
  have hd : HasDerivAt J
      (-(2 * π * (5 * axP t ^ 2 + 2 * axE t * axQ t - 7 * axE t ^ 2 * axP t))) t := by
    have he := hasDerivAt_axE ht
    have hp := hasDerivAt_axP ht
    have hq := hasDerivAt_axQ ht
    refine ((((he.mul hp).sub hq).div_const 3).const_mul (-(252 / 5))).sub
      (hq.const_mul 24) |>.congr_deriv ?_
    ring
  have h1 := hanti.derivWithin_nonpos (x := t)
  rw [derivWithin_of_isOpen isOpen_Ioi ht, hd.deriv, neg_nonpos] at h1
  exact nonneg_of_mul_nonneg_right h1 (by have := Real.pi_pos; positivity)

/-! ### Monotonicity -/

/-- The factor of the derivative of `numF / numG` at `i t` that determines its sign. -/
private def wronskian (e v w : ℝ) : ℝ :=
  (26 * v ^ 9 + 182 * v ^ 8 * w + 619 * v ^ 7 * w ^ 2 + 1332 * v ^ 6 * w ^ 3 +
      1820 * v ^ 5 * w ^ 4 + 1420 * v ^ 4 * w ^ 5 + 411 * v ^ 3 * w ^ 6 - 202 * v ^ 2 * w ^ 7 -
      176 * v * w ^ 8 - 32 * w ^ 9) +
    e * (-20 * v ^ 8 - 130 * v ^ 7 * w - 296 * v ^ 6 * w ^ 2 - 230 * v ^ 5 * w ^ 3 +
      194 * v ^ 4 * w ^ 4 + 616 * v ^ 3 * w ^ 5 + 634 * v ^ 2 * w ^ 6 + 320 * v * w ^ 7 +
      64 * w ^ 8) -
    e ^ 2 * (46 * v ^ 7 + 276 * v ^ 6 * w + 706 * v ^ 5 * w ^ 2 + 1016 * v ^ 4 * w ^ 3 +
      868 * v ^ 3 * w ^ 4 + 440 * v ^ 2 * w ^ 5 + 144 * v * w ^ 6 + 32 * w ^ 7)

private lemma hasDerivAt_pow_mul_pow (ht : 0 < t) (j k : ℕ) :
    HasDerivAt (fun t ↦ axV t ^ j * axW t ^ k) (-(2 * π * (axV t ^ j * axW t ^ k *
      ((j + k) * axE t + (j - 2 * k) * axV t + (2 * j - k) * axW t) / 6))) t := by
  have h1 : HasDerivAt (fun t ↦ axV t ^ j)
      (-(2 * π * (j * axV t ^ j * (axE t + axV t + 2 * axW t) / 6))) t := by
    refine ((hasDerivAt_axV ht).pow j).congr_deriv ?_
    rcases j with _ | j
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]; ring
  have h2 : HasDerivAt (fun t ↦ axW t ^ k)
      (-(2 * π * (k * axW t ^ k * (axE t - 2 * axV t - axW t) / 6))) t := by
    refine ((hasDerivAt_axW ht).pow k).congr_deriv ?_
    rcases k with _ | k
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]; ring
  exact (h1.mul h2).congr_deriv (by ring)

private lemma hasDerivAt_wronskian (ht : 0 < t) :
    HasDerivAt (fun t ↦ wronskian (axE t) (axV t) (axW t) / ((axV t + axW t) ^ 5 * axW t ^ 3))
      (-(2 * π * (9 / 2 * (5 * axP t ^ 2 + 2 * axE t * axQ t - 7 * axE t ^ 2 * axP t) *
        (axV t ^ 2 * (2 * axV t ^ 2 + 7 * axV t * axW t + 7 * axW t ^ 2)) /
          ((axV t + axW t) ^ 3 * axW t ^ 3)))) t := by
  have he := hasDerivAt_axE ht
  have v0 := axV_pos ht
  have w0 := axW_pos ht
  have u0 : 0 < axV t + axW t := by positivity
  have h := hasDerivAt_pow_mul_pow ht
  have hA := ((h 9 0).const_mul 26).add (((h 8 1).const_mul 182).add (((h 7 2).const_mul
    619).add (((h 6 3).const_mul 1332).add (((h 5 4).const_mul 1820).add (((h 4 5).const_mul
    1420).add (((h 3 6).const_mul 411).add (((h 2 7).const_mul (-202)).add (((h 1 8).const_mul
    (-176)).add (((h 0 9).const_mul (-32)))))))))))
  have hB := ((h 8 0).const_mul (-20)).add (((h 7 1).const_mul (-130)).add (((h 6 2).const_mul
    (-296)).add (((h 5 3).const_mul (-230)).add (((h 4 4).const_mul 194).add (((h 3 5).const_mul
    616).add (((h 2 6).const_mul 634).add (((h 1 7).const_mul 320).add (((h 0 8).const_mul
    64)))))))))
  have hC := ((h 7 0).const_mul 46).add (((h 6 1).const_mul 276).add (((h 5 2).const_mul
    706).add (((h 4 3).const_mul 1016).add (((h 3 4).const_mul 868).add (((h 2 5).const_mul
    440).add (((h 1 6).const_mul 144).add (((h 0 7).const_mul 32))))))))
  have hd := (((hasDerivAt_axV ht).add (hasDerivAt_axW ht)).pow 5).mul ((hasDerivAt_axW ht).pow 3)
  refine ((((hA.add (he.mul hB)).sub ((he.pow 2).mul hC)).div hd (by
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]; positivity)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp only [wronskian, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, Pi.div_apply]
    ring
  · simp only [axP, axQ, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply]
    push_cast
    field_simp
    ring

private lemma hasDerivAt_ratio (ht : 0 < t) :
    HasDerivAt (fun t ↦ numF (axE t) (axP t) (axQ t) / numG (axV t) (axW t))
      (-(2 * π * (105 / 8 * axW t ^ 2 * wronskian (axE t) (axV t) (axW t) /
        (axV t ^ 5 * (2 * axV t ^ 2 + 7 * axV t * axW t + 7 * axW t ^ 2) ^ 2)))) t := by
  have he := hasDerivAt_axE ht
  have hp := hasDerivAt_axP ht
  have hq := hasDerivAt_axQ ht
  have v0 := axV_pos ht
  have w0 := axW_pos ht
  have h := hasDerivAt_pow_mul_pow ht
  have hF := (((((he.pow 2).mul (hp.pow 3)).const_mul 49).sub
    (((he.pow 2).mul (hq.pow 2)).const_mul 25)).sub (((he.mul (hp.pow 2)).mul hq).const_mul 48)).sub
      ((hp.pow 4).const_mul 25) |>.add ((hp.mul (hq.pow 2)).const_mul 49)
  have hG := ((h 7 0).const_mul 2).add (((h 6 1).const_mul 7).add ((h 5 2).const_mul 7))
  have hG0 : 0 < numG (axV t) (axW t) := by rw [numG]; positivity
  refine ((hF.div hG ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · refine ne_of_gt (lt_of_lt_of_eq hG0 ?_)
    simp only [numG, Pi.add_apply]
    ring
  · simp only [numF, numG, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, Pi.div_apply]
    ring
  · simp only [wronskian, axP, axQ, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply]
    push_cast
    field_simp
    ring

private lemma wronskian_nonneg (ht : 0 < t) : 0 ≤ wronskian (axE t) (axV t) (axW t) := by
  have hu : ∀ s, 0 < s → 0 < (axV s + axW s) ^ 5 * axW s ^ 3 := fun s hs ↦ by
    have := axV_pos hs; have := axW_pos hs; positivity
  have hanti : AntitoneOn
      (fun t ↦ wronskian (axE t) (axV t) (axW t) / ((axV t + axW t) ^ 5 * axW t ^ 3)) (Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun t ht ↦ (hasDerivAt_wronskian ht).continuousAt.continuousWithinAt) (fun t ht ↦
        (hasDerivAt_wronskian (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have ht : 0 < t := interior_subset ht
    have := axV_pos ht; have := axW_pos ht; have := extremal_nonneg ht
    rw [(hasDerivAt_wronskian ht).deriv, neg_nonpos]
    positivity
  have hlim : Tendsto
      (fun t ↦ wronskian (axE t) (axV t) (axW t) / ((axV t + axW t) ^ 5 * axW t ^ 3)) atTop
      (𝓝 0) := by
    have h1 : Continuous fun p : ℝ × ℝ × ℝ ↦ wronskian p.1 p.2.1 p.2.2 := by
      unfold wronskian; fun_prop
    have h2 := (h1.tendsto (1, 0, 1)).comp
      (tendsto_axE.prodMk_nhds (tendsto_axV.prodMk_nhds tendsto_axW))
    have h3 := ((tendsto_axV.add tendsto_axW).pow 5).mul (tendsto_axW.pow 3)
    have h4 := h2.div h3 (by norm_num)
    rwa [show wronskian 1 0 1 = 0 by norm_num [wronskian], zero_div] at h4
  have h0 : 0 ≤ wronskian (axE t) (axV t) (axW t) / ((axV t + axW t) ^ 5 * axW t ^ 3) := by
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop t] with s hs
    exact hanti ht (ht.trans_le hs) hs
  rwa [le_div_iff₀ (hu t ht), zero_mul] at h0

-- The polynomial `numG` is positive at positive arguments.
lemma numG_pos {v w : ℝ} (hv : 0 < v) (hw : 0 < w) : 0 < numG v w := by
  rw [numG]; positivity

-- The quotient of the values of `numF` and `numG` at `i t` is antitone in `t > 0`.
lemma antitoneOn_ratio :
    AntitoneOn (fun t ↦ numF (axE t) (axP t) (axQ t) / numG (axV t) (axW t)) (Ioi 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (fun t ht ↦ (hasDerivAt_ratio ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hasDerivAt_ratio (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ ?_
  have ht : 0 < t := interior_subset ht
  have := axV_pos ht; have := axW_pos ht; have := wronskian_nonneg ht
  rw [(hasDerivAt_ratio ht).deriv, neg_nonpos]
  positivity

/-! ### The limit at the origin -/

-- For `t > 0`, the value of `numF` at `i / t` in terms of the values of `numF`, `numA` and `numB`
-- at `i t`.
lemma numF_inv (ht : 0 < t) : numF (axE t⁻¹) (axP t⁻¹) (axQ t⁻¹) =
    t ^ 14 * (t ^ 2 * numF (axE t) (axP t) (axQ t) - 6 * t / π * numA (axE t) (axP t) (axQ t) +
      36 / π ^ 2 * numB (axP t) (axQ t)) := by
  have := Real.pi_ne_zero
  rw [axE_inv ht, axP_inv ht, axQ_inv ht, numF, numF, numA, numB]
  field_simp
  ring

-- For `t > 0`, the value of `numG` at `i / t` in terms of its value at `i t` with exchanged
-- arguments.
lemma numG_inv (ht : 0 < t) :
    numG (axV t⁻¹) (axW t⁻¹) = t ^ 14 * numG (axW t) (axV t) := by
  rw [axV_inv ht, axW_inv ht, numG, numG]
  ring

private lemma tendsto_ratio_inv : Tendsto
    (fun t ↦ numF (axE t⁻¹) (axP t⁻¹) (axQ t⁻¹) / numG (axV t⁻¹) (axW t⁻¹)) atTop
    (𝓝 (432 / π ^ 2)) := by
  have hv := tendsto_axV
  have hw := tendsto_axW
  have he := tendsto_axE
  have hp : Tendsto axP atTop (𝓝 1) := by
    simpa [axP] using! ((hv.pow 2).add (hv.mul hw)).add (hw.pow 2)
  have hq : Tendsto axQ atTop (𝓝 1) := by
    have := ((((hv.const_mul 2).add hw).mul (hv.add (hw.const_mul 2))).mul (hw.sub hv)).div_const 2
    norm_num at this
    simpa [axQ] using! this
  -- the numerators vanish at the values `1` of the three Eisenstein series
  have dp : Tendsto (fun t ↦ t ^ 2 * (axP t - 1)) atTop (𝓝 0) := by
    have := (tendsto_sq_mul_axV.mul (hv.add hw)).add (tendsto_sq_mul_axW.mul (hw.add_const 1))
    simp only [zero_mul, add_zero] at this
    exact this.congr fun t ↦ by rw [axP]; ring
  have dq : Tendsto (fun t ↦ t ^ 2 * (axQ t - 1)) atTop (𝓝 0) := by
    have := (tendsto_sq_mul_axV.mul ((((hv.pow 2).const_mul (-2)).sub
      ((hv.mul hw).const_mul 3)).add ((hw.pow 2).const_mul 3) |>.div_const 2)).add
      (tendsto_sq_mul_axW.mul (((hw.pow 2).add hw).add_const 1))
    simp only [zero_mul, add_zero] at this
    exact this.congr fun t ↦ by rw [axQ]; ring
  have de := tendsto_sq_mul_axE
  have cF : Tendsto (fun t ↦ t ^ 2 * numF (axE t) (axP t) (axQ t)) atTop (𝓝 0) := by
    have := ((de.mul (((he.add_const 1).mul (((hp.pow 3).const_mul 49).sub
      ((hq.pow 2).const_mul 25))).sub (((hp.pow 2).mul hq).const_mul 48))).add
      (dp.mul ((((((hp.pow 2).add hp).add_const 1).const_mul 49).sub
        ((hq.mul (hp.add_const 1)).const_mul 48)).sub ((((hp.pow 3).add (hp.pow 2)).add
          hp |>.add_const 1).const_mul 25) |>.add ((hq.pow 2).const_mul 49)))).add
      (dq.mul ((hq.sub_const 1).const_mul 24))
    simp only [zero_mul, add_zero] at this
    exact this.congr fun t ↦ by rw [numF]; ring
  have cA : Tendsto (fun t ↦ t * numA (axE t) (axP t) (axQ t)) atTop (𝓝 0) := by
    have := ((de.mul ((((hp.pow 3).const_mul 49).sub ((hq.pow 2).const_mul 25)).const_mul 2)).add
      (dp.mul ((((hp.pow 2).add hp).add_const 1 |>.const_mul 98).sub
        ((hq.mul (hp.add_const 1)).const_mul 48)))).sub
      (dq.mul ((hq.const_mul 50).add_const 98))
    simp only [zero_mul, add_zero, sub_zero] at this
    have h1 := tendsto_inv_atTop_zero.mul this
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [numA]
    field_simp
    ring
  have cB : Tendsto (fun t ↦ numB (axP t) (axQ t)) atTop (𝓝 24) := by
    have := ((hp.pow 3).const_mul 49).sub ((hq.pow 2).const_mul 25)
    norm_num at this
    exact this
  have cG : Tendsto (fun t ↦ numG (axW t) (axV t)) atTop (𝓝 2) := by
    have := (hw.pow 5).mul ((((hw.pow 2).const_mul 2).add ((hw.const_mul 7).mul hv)).add
      ((hv.pow 2).const_mul 7))
    norm_num at this
    exact this
  have h := (((cF.sub (cA.const_mul (6 / π))).add (cB.const_mul (36 / π ^ 2)))).div cG two_ne_zero
  rw [show (0 - 6 / π * 0 + 36 / π ^ 2 * 24) / 2 = 432 / π ^ 2 by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [numF_inv ht, numG_inv ht, mul_div_mul_left _ _ (by positivity), Pi.div_apply]
  congr 1
  ring

-- For `t > 0`, the value of `numF` at `i t` is at most `432 / π²` times the value of `numG`.
lemma numF_le_numG (ht : 0 < t) :
    numF (axE t) (axP t) (axQ t) ≤ 432 / π ^ 2 * numG (axV t) (axW t) := by
  rw [← div_le_iff₀ (numG_pos (axV_pos ht) (axW_pos ht))]
  refine ge_of_tendsto tendsto_ratio_inv ?_
  filter_upwards [eventually_ge_atTop t⁻¹, eventually_gt_atTop 0] with s hs hs0
  exact antitoneOn_ratio (inv_pos.mpr hs0) ht ((inv_le_comm₀ ht hs0).mp hs)

end

end MathlibExt.Analysis.CohnElkiesMagicFunctionDimTwentyFour.Internal
