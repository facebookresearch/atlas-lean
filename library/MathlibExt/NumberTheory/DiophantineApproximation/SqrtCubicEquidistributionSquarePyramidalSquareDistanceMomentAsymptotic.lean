/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import MathlibExt.NumberTheory.DiophantineApproximation.DistRoundPowFourierExpansion
public import MathlibExt.NumberTheory.DiophantineApproximation.SquarePyramidalEquidistribution
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import MathlibExt.NumberTheory.DiophantineApproximation.SquarePyramidalMoments

/-! # Moments of the distance from square pyramidal numbers to the nearest square

This module proves `MetaMathlibExt.squarePyramidalSquareDistance_moment_asymptotic`, the
asymptotic formula with error `O_k(x^{3k/2 + 3/4})` for the power sums of the distance from the
square pyramidal numbers to the nearest square.

Write `r_n` for the square root of the `n`-th square pyramidal number `P_n`. The distance is
`a_n = ‖r_n‖ (r_n + round r_n)`, and `r_n + round r_n` is `2 r_n + O(1)`, which is
`(2 / √3) n^{3/2} + O(√n)`. Hence `a_n^k` is `(2 / √3)^k n^{3k/2} ‖r_n‖^k` up to
`O_k(n^{3k/2 - 1})`. Summation by parts against the bound
`MetaMathlibExt.sum_dist_round_sqrt_squarePyramidal_pow` for the partial sums of `‖r_n‖^k`
reduces the claim to the elementary estimate of `∑ n^{3k/2}`, which follows from Bernoulli's
inequality.
-/

open Filter

namespace MetaMathlibExt

@[expose] public section

section Helpers

/-- The closed form `P_n = n (n + 1) (2n + 1) / 6` of the square pyramidal number. -/
private lemma spsd_closed_form (n : ℕ) :
    (squarePyramidalNumber n : ℝ) = n * ((n : ℝ) + 1) * (2 * n + 1) / 6 := by
  induction n with
  | zero => simp [squarePyramidalNumber]
  | succ n ih =>
    have h : squarePyramidalNumber (n + 1) = squarePyramidalNumber n + (n + 1) ^ 2 :=
      Finset.sum_Icc_succ_top (by omega) _
    rw [h, Nat.cast_add, ih]
    push_cast
    ring

/-- The distance to the nearest square factors as `‖r‖ (r + round r)` with `r = √P_n`. -/
private lemma spsd_dist_eq (n : ℕ) :
    (squarePyramidalSquareDistance n : ℝ) =
      |√(squarePyramidalNumber n : ℝ) - round √(squarePyramidalNumber n : ℝ)| *
        (√(squarePyramidalNumber n : ℝ) + round √(squarePyramidalNumber n : ℝ)) := by
  unfold squarePyramidalSquareDistance
  set P := squarePyramidalNumber n
  set s := Nat.sqrt P
  have h1 : s ^ 2 ≤ P := Nat.sqrt_le' P
  have h2 : P < (s + 1) ^ 2 := Nat.lt_succ_sqrt' P
  have e : (s + 1) ^ 2 = s ^ 2 + 2 * s + 1 := by ring
  set r := √(P : ℝ) with hr
  have hrr : r ^ 2 = P := Real.sq_sqrt (Nat.cast_nonneg _)
  have h1' : (s : ℝ) ^ 2 ≤ P := by exact_mod_cast h1
  have h2' : (P : ℝ) < ((s : ℝ) + 1) ^ 2 := by exact_mod_cast h2
  have hsr : (s : ℝ) ≤ r := (Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr h1'
  have hrs : r < s + 1 := (Real.sqrt_lt' (by positivity)).mpr h2'
  rcases le_or_gt (P - s ^ 2) ((s + 1) ^ 2 - P) with h | h
  · rw [min_eq_left h]
    have hle : P ≤ s ^ 2 + s := by
      rw [e] at h
      generalize s ^ 2 = t at h h1 ⊢
      omega
    have hle' : (P : ℝ) ≤ (s : ℝ) ^ 2 + s := by exact_mod_cast hle
    have hlt : r < s + 1 / 2 := (Real.sqrt_lt' (by positivity)).mpr (by nlinarith)
    have hround : round r = (s : ℤ) := by
      rw [round_eq, Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hround, Nat.cast_sub h1]
    push_cast
    rw [abs_of_nonneg (by linarith)]
    linear_combination (-1 : ℝ) * hrr
  · rw [min_eq_right h.le]
    have hge : s ^ 2 + s + 1 ≤ P := by
      rw [e] at h h2
      generalize s ^ 2 = t at h h1 h2 ⊢
      omega
    have hge' : (s : ℝ) ^ 2 + s + 1 ≤ P := by exact_mod_cast hge
    have hgt : (s : ℝ) + 1 / 2 ≤ r :=
      (Real.le_sqrt (by positivity) (Nat.cast_nonneg _)).mpr (by nlinarith)
    have hround : round r = (s : ℤ) + 1 := by
      rw [round_eq, Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hround, Nat.cast_sub h2.le]
    push_cast
    rw [abs_of_nonpos (by linarith)]
    linear_combination hrr

/-- `(t √t)^k = t^{3k/2}` for `t ≥ 0`. -/
private lemma spsd_pow_three_halves {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    (t * √t) ^ k = t ^ (3 / 2 * (k : ℝ)) := by
  rw [Real.rpow_mul_natCast ht, Real.sqrt_eq_rpow, ← Real.rpow_one_add' ht (by norm_num)]
  norm_num

/-- The pointwise comparison of `a_n^k` with `(2 / √3)^k n^{3k/2} ‖r_n‖^k`. -/
private lemma spsd_term_bound (k : ℕ) (n : ℕ) (hn : 1 ≤ n) :
    |(squarePyramidalSquareDistance n : ℝ) ^ k -
        (2 / √3) ^ k * (n : ℝ) ^ (3 / 2 * (k : ℝ)) *
          |√(squarePyramidalNumber n : ℝ) - round √(squarePyramidalNumber n : ℝ)| ^ k| ≤
      4 * k * 3 ^ (k - 1) * (√n * (n * √n) ^ (k - 1)) := by
  have hdist := spsd_dist_eq n
  have hrsq : √(squarePyramidalNumber n : ℝ) ^ 2 = n * ((n : ℝ) + 1) * (2 * n + 1) / 6 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg _), spsd_closed_form]
  have hround := abs_sub_round √(squarePyramidalNumber n : ℝ)
  have hr0 : 0 ≤ √(squarePyramidalNumber n : ℝ) := Real.sqrt_nonneg _
  set r := √(squarePyramidalNumber n : ℝ)
  set d := |r - round r| with hd
  set w := r + round r with hw
  have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr hx
  have hsn : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (by linarith)
  set u := (n : ℝ) * √n with hu
  have hu1 : 1 ≤ u := one_le_mul_of_one_le_of_one_le hx hsq
  have hu2 : u ^ 2 = (n : ℝ) ^ 3 := by rw [hu, mul_pow, hsn]; ring
  have h3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3a : 1 ≤ √(3 : ℝ) := Real.one_le_sqrt.mpr (by norm_num)
  have h3b : √(3 : ℝ) ≤ 2 := by nlinarith [Real.sqrt_nonneg (3 : ℝ)]
  have hβ1 : 1 ≤ 2 / √(3 : ℝ) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hβ2 : 2 / √(3 : ℝ) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  set v := 2 / √3 * u with hv
  have hv0 : u ≤ v := by rw [hv]; nlinarith
  have hv1 : v ≤ 2 * u := by rw [hv]; nlinarith
  have hvsq : v ^ 2 = 4 / 3 * (n : ℝ) ^ 3 := by
    rw [hv, mul_pow, div_pow, h3, hu2]
    ring
  have hdiff : (2 * r - v) * (2 * r + v) = 2 * (n : ℝ) ^ 2 + 2 / 3 * n := by
    linear_combination 4 * hrsq - hvsq
  have hv_le : v ≤ 2 * r := by
    apply (sq_le_sq₀ (by linarith) (by linarith)).mp
    nlinarith
  have h2rv : 2 * r - v ≤ 3 * √n := by
    have hpos : 0 < u := by linarith
    have hmul : (2 * r - v) * u ≤ 3 * √n * u := by
      calc (2 * r - v) * u ≤ (2 * r - v) * (2 * r + v) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ = 2 * (n : ℝ) ^ 2 + 2 / 3 * n := hdiff
        _ ≤ 3 * (n : ℝ) ^ 2 := by nlinarith
        _ = 3 * √n * u := by rw [hu]; linear_combination (-3 * (n : ℝ)) * hsn
    exact le_of_mul_le_mul_right hmul hpos
  have hw2 : |w - 2 * r| ≤ 1 / 2 := by
    rw [hw, show r + round r - 2 * r = -(r - round r) by ring, abs_neg]
    exact hround
  have hwv : |w - v| ≤ 4 * √n := by
    calc |w - v| = |(w - 2 * r) + (2 * r - v)| := by ring_nf
      _ ≤ |w - 2 * r| + |2 * r - v| := abs_add_le _ _
      _ ≤ 1 / 2 + 3 * √n := by
          rw [abs_of_nonneg (by linarith : 0 ≤ 2 * r - v)]
          linarith
      _ ≤ 4 * √n := by linarith
  have hrle : r ≤ u := by
    apply (sq_le_sq₀ hr0 (by linarith)).mp
    rw [hrsq, hu2]
    nlinarith
  have hwabs : |w| ≤ 3 * u := by
    have hw' := abs_le.mp hw2
    rw [abs_le]
    constructor <;> linarith
  have hvabs : |v| ≤ 3 * u := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hmax : max |w| |v| ≤ 3 * u := max_le hwabs hvabs
  have hd1 : |d ^ k| ≤ 1 := by
    rw [abs_pow, hd, abs_abs]
    exact pow_le_one₀ (abs_nonneg _) (hround.trans (by norm_num))
  have key : (squarePyramidalSquareDistance n : ℝ) ^ k -
      (2 / √3) ^ k * (n : ℝ) ^ (3 / 2 * (k : ℝ)) * d ^ k = d ^ k * (w ^ k - v ^ k) := by
    rw [hdist, ← spsd_pow_three_halves (by linarith) k, hv, mul_pow, mul_pow]
    ring
  rw [key, abs_mul]
  calc |d ^ k| * |w ^ k - v ^ k| ≤ 1 * (|w - v| * k * max |w| |v| ^ (k - 1)) :=
        mul_le_mul hd1 (abs_pow_sub_pow_le w v k) (abs_nonneg _) zero_le_one
    _ ≤ 1 * (4 * √n * k * (3 * u) ^ (k - 1)) := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- Summation by parts: partial sums bounded by `B` and a monotone nonnegative weight `b`. -/
private lemma spsd_abel (b e : ℕ → ℝ) (B : ℝ) (hb : Monotone b) (hb1 : 0 ≤ b 1) (N : ℕ)
    (hS : ∀ j ≤ N, |∑ m ∈ Finset.Icc 1 j, e m| ≤ B) :
    |∑ n ∈ Finset.Icc 1 N, b n * e n| ≤ 2 * b (N + 1) * B := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hS 0 (Nat.zero_le _))
  have key : ∀ M ≤ N, |∑ n ∈ Finset.Icc 1 M, b n * e n -
      b (M + 1) * ∑ m ∈ Finset.Icc 1 M, e m| ≤ (b (M + 1) - b 1) * B := by
    intro M
    induction M with
    | zero => intro _; simp
    | succ M ih =>
      intro hM
      have h1 := ih (by omega)
      have h2 := hS (M + 1) hM
      rw [Finset.sum_Icc_succ_top (by omega)] at h2
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
      have hmono : b (M + 1) ≤ b (M + 1 + 1) := hb (by omega)
      set A := ∑ n ∈ Finset.Icc 1 M, b n * e n
      set S := ∑ m ∈ Finset.Icc 1 M, e m
      have h3 : |(b (M + 1 + 1) - b (M + 1)) * (S + e (M + 1))| ≤
          (b (M + 1 + 1) - b (M + 1)) * B := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hmono)]
        exact mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hmono)
      rw [abs_le] at h1 h3 ⊢
      constructor <;> nlinarith
  have hbN : 0 ≤ b (N + 1) := hb1.trans (hb (by omega))
  have hk := key N le_rfl
  have hSN := hS N le_rfl
  have hprod : |b (N + 1) * ∑ m ∈ Finset.Icc 1 N, e m| ≤ b (N + 1) * B := by
    rw [abs_mul, abs_of_nonneg hbN]
    exact mul_le_mul_of_nonneg_left hSN hbN
  rw [abs_le] at hk hprod ⊢
  constructor <;> nlinarith

/-- The tangent line inequality `t^p + p t^{p-1} h ≤ (t + h)^p` for `p ≥ 1`. -/
private lemma spsd_tangent {p t h : ℝ} (hp : 1 ≤ p) (ht : 0 < t) (hh : -t ≤ h) :
    t ^ p + p * t ^ (p - 1) * h ≤ (t + h) ^ p := by
  have hs : -1 ≤ h / t := by rw [le_div_iff₀ ht]; linarith
  have hb := one_add_mul_self_le_rpow_one_add hs hp
  have e1 : t + h = t * (1 + h / t) := by field_simp
  rw [e1, Real.mul_rpow ht.le (by linarith), Real.rpow_sub_one ht.ne' p]
  have htp : 0 < t ^ p := Real.rpow_pos_of_pos ht p
  calc t ^ p + p * (t ^ p / t) * h = t ^ p * (1 + p * (h / t)) := by ring
    _ ≤ t ^ p * (1 + h / t) ^ p := mul_le_mul_of_nonneg_left hb htp.le

/-- Comparison of `∑_{n ≤ N} n^α` with `N^{α + 1} / (α + 1)`. -/
private lemma spsd_sum_rpow {α : ℝ} (hα : 0 < α) (N : ℕ) :
    (N : ℝ) ^ (α + 1) / (α + 1) ≤ ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ α ∧
      ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ α ≤ (N : ℝ) ^ (α + 1) / (α + 1) + (N : ℝ) ^ α := by
  have hp : 1 ≤ α + 1 := by linarith
  have hp0 : 0 < α + 1 := by linarith
  induction N with
  | zero => simp [Real.zero_rpow hp0.ne', Real.zero_rpow hα.ne']
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    obtain ⟨ih1, ih2⟩ := ih
    push_cast
    have hN1 : (0 : ℝ) < N + 1 := by positivity
    have h1 := spsd_tangent (h := -1) hp hN1 (by linarith)
    rw [show (N : ℝ) + 1 + -1 = N by ring, show α + 1 - 1 = α by ring] at h1
    have h2 : (N : ℝ) ^ (α + 1) + (α + 1) * (N : ℝ) ^ α ≤ ((N : ℝ) + 1) ^ (α + 1) := by
      rcases Nat.eq_zero_or_pos N with hN | hN
      · subst hN
        simp [Real.zero_rpow hp0.ne', Real.zero_rpow hα.ne']
      · have h := spsd_tangent (h := 1) hp (Nat.cast_pos.mpr hN) (by linarith)
        rwa [show α + 1 - 1 = α by ring, mul_one] at h
    constructor
    · have h : ((N : ℝ) + 1) ^ (α + 1) / (α + 1) ≤
          (N : ℝ) ^ (α + 1) / (α + 1) + ((N : ℝ) + 1) ^ α := by
        rw [div_le_iff₀ hp0, add_mul, div_mul_cancel₀ _ hp0.ne']
        linarith
      linarith
    · have h : (N : ℝ) ^ (α + 1) / (α + 1) + (N : ℝ) ^ α ≤
          ((N : ℝ) + 1) ^ (α + 1) / (α + 1) := by
        rw [le_div_iff₀ hp0, add_mul, div_mul_cancel₀ _ hp0.ne']
        linarith
      linarith

/-- Replacing `x` by `⌊x⌋` in `x^{α + 1}` costs at most `(α + 1) x^α`. -/
private lemma spsd_floor_gap {α x : ℝ} (hα : 0 < α) (hx : 1 ≤ x) :
    x ^ (α + 1) - (⌊x⌋₊ : ℝ) ^ (α + 1) ≤ (α + 1) * x ^ α := by
  have hx0 : 0 < x := by linarith
  have hN := Nat.floor_le hx0.le
  have hN' := Nat.lt_floor_add_one x
  have h := spsd_tangent (p := α + 1) (h := (⌊x⌋₊ : ℝ) - x) (by linarith) hx0
    (by linarith [Nat.cast_nonneg (α := ℝ) ⌊x⌋₊])
  rw [show x + ((⌊x⌋₊ : ℝ) - x) = ⌊x⌋₊ by ring, show α + 1 - 1 = α by ring] at h
  have hxa : 0 ≤ x ^ α := Real.rpow_nonneg hx0.le α
  nlinarith [mul_le_mul_of_nonneg_left (by linarith : x - ⌊x⌋₊ ≤ 1)
    (by positivity : 0 ≤ (α + 1) * x ^ α)]

end Helpers

/-- **Moments of the distance from square pyramidal numbers to the nearest square.** Let $a_n$
be the distance from the $n$-th square pyramidal number to the nearest square, and for a
positive integer $k$ and real $x \ge 1$ let $M_k(x) = \sum_{1 \le n \le x} a_n^k$. For every
positive integer $k$ there is a real constant $C_k$ such that for every real $x \ge 1$,
$$\Bigl|M_k(x) - \frac{x^{3k/2 + 1}}{3^{k/2} (3k/2 + 1)(k + 1)}\Bigr| \le C_k x^{3k/2 + 3/4}.$$

Source: Anji Dong, Katerina Saettone, Kendra Song and Alexandru Zaharescu, *An Equidistribution
Result for Differences Associated with Square Pyramidal Numbers*, Journal of Integer Sequences 29
(2026), Article 26.5.5, Theorem 3 (`jis-2026-26.5.5-thm-3`); arXiv:2412.10097v2 states the error
`O_k(x^{3k/2 + 11/12})`. -/
public theorem squarePyramidalSquareDistance_moment_asymptotic (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (squarePyramidalSquareDistance n : ℝ) ^ k -
          x ^ (3 / 2 * (k : ℝ) + 1) /
            ((3 : ℝ) ^ ((k : ℝ) / 2) * (3 / 2 * (k : ℝ) + 1) * ((k : ℝ) + 1))| ≤
        C * x ^ (3 / 2 * (k : ℝ) + 3 / 4)
    := by
  obtain ⟨C₀, hC₀⟩ := sum_dist_round_sqrt_squarePyramidal_pow k hk
  have hC₀0 : 0 ≤ C₀ := by
    have h := hC₀ 1 le_rfl
    rw [Real.one_rpow, mul_one] at h
    exact (abs_nonneg _).trans h
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  set α : ℝ := 3 / 2 * (k : ℝ) with hα
  have hα0 : 0 < α := by positivity
  set μ : ℝ := 1 / (2 ^ k * ((k : ℝ) + 1)) with hμ
  set c : ℝ := (2 / √3) ^ k with hc
  set g : ℕ → ℝ := fun n =>
    |√(squarePyramidalNumber n : ℝ) - round √(squarePyramidalNumber n : ℝ)| ^ k with hg
  set KA : ℝ := 4 * k * 3 ^ (k - 1) with hKA
  have hμ0 : 0 ≤ μ := by positivity
  have hc0 : 0 ≤ c := by positivity
  have hKA0 : 0 ≤ KA := by positivity
  refine ⟨KA + c * (2 * 2 ^ α * C₀) + c * μ, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  set N := ⌊x⌋₊ with hN
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0.le
  have hxα : 0 ≤ x ^ α := Real.rpow_nonneg hx0.le α
  have hxα' : x ^ α ≤ x ^ (α + 3 / 4) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  -- The pointwise approximation error.
  have hA : |∑ n ∈ Finset.Icc 1 N, ((squarePyramidalSquareDistance n : ℝ) ^ k -
      c * (n : ℝ) ^ α * g n)| ≤ KA * x ^ α := by
    calc _ ≤ ∑ n ∈ Finset.Icc 1 N, |(squarePyramidalSquareDistance n : ℝ) ^ k -
          c * (n : ℝ) ^ α * g n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 N, KA * (√x * (x * √x) ^ (k - 1)) := by
          apply Finset.sum_le_sum
          intro n hn
          have hn1 := (Finset.mem_Icc.mp hn).1
          have hnx : (n : ℝ) ≤ x := (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans hNx
          refine (spsd_term_bound k n hn1).trans ?_
          gcongr
      _ = N * (KA * (√x * (x * √x) ^ (k - 1))) := by simp
      _ ≤ x * (KA * (√x * (x * √x) ^ (k - 1))) := by gcongr
      _ = KA * x ^ α := by
          rw [hα, ← spsd_pow_three_halves hx0.le k]
          obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
          rw [Nat.add_sub_cancel, pow_succ]
          ring
  -- Summation by parts against the partial sums of `g`.
  have hB : |∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ α * (g n - μ)| ≤
      2 * 2 ^ α * C₀ * x ^ (α + 3 / 4) := by
    have hS : ∀ j ≤ N, |∑ m ∈ Finset.Icc 1 j, (g m - μ)| ≤ C₀ * x ^ (3 / 4 : ℝ) := by
      intro j hj
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · subst h0
        rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, abs_zero]
        positivity
      · have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hpos
        have h := hC₀ j hj1
        rw [Nat.floor_natCast] at h
        have hjx : (j : ℝ) ≤ x := (Nat.cast_le.mpr hj).trans hNx
        have heq : ∑ m ∈ Finset.Icc 1 j, (g m - μ) = ∑ n ∈ Finset.Icc 1 j,
            |√(squarePyramidalNumber n : ℝ) - round √(squarePyramidalNumber n : ℝ)| ^ k -
              j / (2 ^ k * ((k : ℝ) + 1)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, hμ]
          simp only [hg, Nat.add_sub_cancel]
          ring
        rw [heq]
        refine h.trans (mul_le_mul_of_nonneg_left ?_ hC₀0)
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) hjx (by norm_num)
    have hmono : Monotone (fun n : ℕ => (n : ℝ) ^ α) := fun a b hab =>
      Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hab) hα0.le
    have h := spsd_abel (fun n : ℕ => (n : ℝ) ^ α) (fun n => g n - μ) _ hmono
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) N hS
    refine h.trans ?_
    have hN1 : ((N + 1 : ℕ) : ℝ) ^ α ≤ 2 ^ α * x ^ α := by
      rw [← Real.mul_rpow (by norm_num) hx0.le]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by push_cast; linarith) hα0.le
    rw [Real.rpow_add hx0]
    have hx34 : 0 ≤ x ^ (3 / 4 : ℝ) := Real.rpow_nonneg hx0.le _
    calc 2 * ((N + 1 : ℕ) : ℝ) ^ α * (C₀ * x ^ (3 / 4 : ℝ))
        ≤ 2 * (2 ^ α * x ^ α) * (C₀ * x ^ (3 / 4 : ℝ)) := by gcongr
      _ = _ := by ring
  -- The sum of the weights.
  have hD : |∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ α - x ^ (α + 1) / (α + 1)| ≤ x ^ α := by
    obtain ⟨h1, h2⟩ := spsd_sum_rpow hα0 N
    have h3 := spsd_floor_gap hα0 hx
    have h4 : (N : ℝ) ^ (α + 1) ≤ x ^ (α + 1) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hNx (by linarith)
    have h5 : (N : ℝ) ^ α ≤ x ^ α := Real.rpow_le_rpow (Nat.cast_nonneg _) hNx hα0.le
    have hp0 : 0 < α + 1 := by linarith
    have h6 : x ^ (α + 1) / (α + 1) - (N : ℝ) ^ (α + 1) / (α + 1) ≤ x ^ α := by
      rw [← sub_div, div_le_iff₀ hp0]
      linarith
    have h7 : (N : ℝ) ^ (α + 1) / (α + 1) ≤ x ^ (α + 1) / (α + 1) := by gcongr
    rw [abs_le]
    constructor <;> linarith
  -- The main term.
  have h3k : (√3 : ℝ) ^ k = (3 : ℝ) ^ ((k : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  have hmain : x ^ (α + 1) / ((3 : ℝ) ^ ((k : ℝ) / 2) * (α + 1) * ((k : ℝ) + 1)) =
      c * μ * (x ^ (α + 1) / (α + 1)) := by
    have h3pos : (0 : ℝ) < 3 ^ ((k : ℝ) / 2) := by positivity
    rw [hc, div_pow, h3k, hμ]
    field_simp
  have hsplit : ∑ n ∈ Finset.Icc 1 N, (squarePyramidalSquareDistance n : ℝ) ^ k =
      ∑ n ∈ Finset.Icc 1 N, ((squarePyramidalSquareDistance n : ℝ) ^ k - c * (n : ℝ) ^ α * g n) +
        c * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ α * (g n - μ) +
          c * μ * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ α := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [hmain, hsplit]
  set A := ∑ n ∈ Finset.Icc 1 N, ((squarePyramidalSquareDistance n : ℝ) ^ k -
    c * (n : ℝ) ^ α * g n)
  set B := ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ α * (g n - μ)
  set D := ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ α
  have hcB : |c * B| ≤ c * (2 * 2 ^ α * C₀ * x ^ (α + 3 / 4)) := by
    rw [abs_mul, abs_of_nonneg hc0]
    exact mul_le_mul_of_nonneg_left hB hc0
  have hcD : |c * μ * (D - x ^ (α + 1) / (α + 1))| ≤ c * μ * x ^ α := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hc0 hμ0)]
    exact mul_le_mul_of_nonneg_left hD (mul_nonneg hc0 hμ0)
  have hKA' : KA * x ^ α ≤ KA * x ^ (α + 3 / 4) := mul_le_mul_of_nonneg_left hxα' hKA0
  have hcμ' : c * μ * x ^ α ≤ c * μ * x ^ (α + 3 / 4) :=
    mul_le_mul_of_nonneg_left hxα' (mul_nonneg hc0 hμ0)
  calc |A + c * B + c * μ * D - c * μ * (x ^ (α + 1) / (α + 1))|
      = |A + c * B + c * μ * (D - x ^ (α + 1) / (α + 1))| := by ring_nf
    _ ≤ |A + c * B| + |c * μ * (D - x ^ (α + 1) / (α + 1))| := abs_add_le _ _
    _ ≤ |A| + |c * B| + |c * μ * (D - x ^ (α + 1) / (α + 1))| := by
        gcongr
        exact abs_add_le _ _
    _ ≤ KA * x ^ (α + 3 / 4) + c * (2 * 2 ^ α * C₀ * x ^ (α + 3 / 4)) +
        c * μ * x ^ (α + 3 / 4) := by linarith
    _ = (KA + c * (2 * 2 ^ α * C₀) + c * μ) * x ^ (α + 3 / 4) := by ring

end

end MetaMathlibExt
