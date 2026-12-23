/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds
import MathlibExt.Analysis.HarmonicAnalysis.OscillatoryIntegral

/-!
# Flat polynomials whose coefficients are almost unimodular

`exists_flat_polynomial`: if `1000 ≤ q` and `17 * q ^ 24 ≤ n + 1`, some polynomial of degree at
most `n` has coefficients `c k` of modulus at most `1`, with `∑ k, (1 - ‖c k‖ ^ 2)` at most
`200 * (n + 1) / q`, and has modulus within `200 * √(n + 1) / q` of `√(n + 1)` on the unit circle.
The statement and its constants are derived here.
-/

public section

namespace MathlibExt.Analysis.UltraflatPolynomials

open Complex MeasureTheory Set OscillatoryIntegral
open scoped Real

/-! ### A phase on a circle of length `2 * X + 2 * X / m` -/

/-- The phase on the main arc `[-X, X]`. -/
private noncomputable def mainPhase (m : ℕ) (X x : ℝ) : ℝ :=
  x ^ 2 / 2 + 32 * X ^ 2 / ((2 * m + 1) * (2 * m + 2)) * (x / X) ^ (2 * m + 2)

/-- The derivative of `mainPhase`. -/
private noncomputable def mainFreq (m : ℕ) (X x : ℝ) : ℝ :=
  x + 32 * X / (2 * m + 1) * (x / X) ^ (2 * m + 1)

/-- The second derivative of `mainPhase`: close to `1` on most of the main arc, and at least `17`
near its two ends. -/
private noncomputable def mainCurv (m : ℕ) (X x : ℝ) : ℝ := 1 + 32 * (x / X) ^ (2 * m)

/-- The value of `mainFreq` at `X`, the largest on the main arc. -/
private noncomputable def topFreq (m : ℕ) (X : ℝ) : ℝ := X * (1 + 32 / (2 * m + 1))

/-- The phase on the return arc `[X, X + 2 * X / m]`: its derivative decreases from `topFreq m X`
to `-topFreq m X`. -/
private noncomputable def returnPhase (m : ℕ) (X x : ℝ) : ℝ :=
  mainPhase m X X + topFreq m X * (x - X) - topFreq m X * m / (2 * X) * (x - X) ^ 2

private theorem hasDerivAt_div_pow (X x : ℝ) (k : ℕ) :
    HasDerivAt (fun x : ℝ => (x / X) ^ k) (k * (x / X) ^ (k - 1) * (1 / X)) x :=
  ((hasDerivAt_id' x).div_const X).fun_pow k

private theorem hasDerivAt_mainPhase {m : ℕ} {X : ℝ} (x : ℝ) :
    HasDerivAt (mainPhase m X) (mainFreq m X x) x := by
  refine ((((hasDerivAt_id' x).fun_pow 2).div_const 2).add ((hasDerivAt_div_pow X x
    (2 * m + 2)).const_mul (32 * X ^ 2 / ((2 * m + 1) * (2 * m + 2))))).congr_deriv ?_
  rw [mainFreq, show 2 * m + 2 - 1 = 2 * m + 1 by omega]
  push_cast
  field_simp

private theorem hasDerivAt_mainFreq {m : ℕ} {X : ℝ} (hX : 0 < X) (x : ℝ) :
    HasDerivAt (mainFreq m X) (mainCurv m X x) x := by
  refine ((hasDerivAt_id' x).add ((hasDerivAt_div_pow X x (2 * m + 1)).const_mul
    (32 * X / (2 * m + 1)))).congr_deriv ?_
  rw [mainCurv, show 2 * m + 1 - 1 = 2 * m by omega]
  push_cast
  field_simp

private theorem hasDerivAt_mainCurv {m : ℕ} {X : ℝ} (x : ℝ) :
    HasDerivAt (mainCurv m X) (64 * m / X * (x / X) ^ (2 * m - 1)) x := by
  refine (((hasDerivAt_div_pow X x (2 * m)).const_mul 32).const_add 1).congr_deriv ?_
  push_cast
  ring

private theorem hasDerivAt_returnPhase {m : ℕ} {X : ℝ} (hX : 0 < X) (x : ℝ) :
    HasDerivAt (returnPhase m X) (topFreq m X - topFreq m X * m / X * (x - X)) x := by
  have h := (hasDerivAt_id' x).sub_const X
  refine (((h.const_mul (topFreq m X)).const_add (mainPhase m X X)).sub
    ((h.fun_pow 2).const_mul (topFreq m X * m / (2 * X)))).congr_deriv ?_
  push_cast
  field_simp

private theorem mainFreq_self {m : ℕ} {X : ℝ} (hX : 0 < X) : mainFreq m X X = topFreq m X := by
  rw [mainFreq, topFreq, div_self hX.ne', one_pow]
  ring

private theorem mainFreq_neg_self {m : ℕ} {X : ℝ} (hX : 0 < X) :
    mainFreq m X (-X) = -topFreq m X := by
  rw [mainFreq, topFreq, neg_div, div_self hX.ne', Odd.neg_one_pow ⟨m, rfl⟩]
  ring

private theorem mainPhase_neg_self {m : ℕ} {X : ℝ} : mainPhase m X (-X) = mainPhase m X X := by
  rw [mainPhase, mainPhase, neg_div, Even.neg_pow ⟨m + 1, by ring⟩ (X / X), neg_sq]

private theorem returnPhase_self (m : ℕ) (X : ℝ) : returnPhase m X X = mainPhase m X X := by
  simp [returnPhase]

private theorem returnPhase_end {m : ℕ} (hm : 0 < m) (X : ℝ) :
    returnPhase m X (X + 2 * X / m) = mainPhase m X X := by
  have h : topFreq m X * m / (2 * X) * (2 * X / m) ^ 2 = topFreq m X * (2 * X / m) := by
    field_simp
  rw [returnPhase, add_sub_cancel_left, h, add_sub_cancel_right]

private theorem le_topFreq {m : ℕ} {X : ℝ} (hX : 0 < X) : X ≤ topFreq m X :=
  le_mul_of_one_le_right hX.le (le_add_of_nonneg_right (by positivity))

private theorem abs_div_le_one {X x : ℝ} (hX : 0 < X) (hx : x ∈ Icc (-X) X) : |x / X| ≤ 1 := by
  rw [abs_div, abs_of_pos hX, div_le_one hX]
  exact abs_le.2 hx

private theorem one_le_mainCurv (m : ℕ) (X x : ℝ) : 1 ≤ mainCurv m X x :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) ((even_two_mul m).pow_nonneg _))

private theorem mainCurv_le {m : ℕ} {X x : ℝ} (hX : 0 < X) (hx : x ∈ Icc (-X) X) :
    mainCurv m X x ≤ 33 := by
  have h1 : (x / X) ^ (2 * m) ≤ 1 := by
    rw [← (even_two_mul m).pow_abs]
    exact pow_le_one₀ (abs_nonneg _) (abs_div_le_one hX hx)
  rw [mainCurv]
  linarith

private theorem abs_mainCurv_deriv_le {m : ℕ} {X x : ℝ} (hX : 0 < X) (hx : x ∈ Icc (-X) X) :
    |64 * m / X * (x / X) ^ (2 * m - 1)| ≤ 64 * m / X := by
  rw [abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 64 * m / X)]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) (abs_div_le_one hX hx))

private theorem le_mainCurv_of_near_end {m : ℕ} {X x : ℝ} (hX : 0 < X)
    (hx : X * (1 - 1 / (4 * m + 1)) ≤ |x|) : 17 ≤ mainCurv m X x := by
  have h0 : 1 / (4 * (m : ℝ) + 1) ≤ 1 :=
    (div_le_one (by positivity)).2 (le_add_of_nonneg_left (by positivity))
  have h1 : 1 - 1 / (4 * (m : ℝ) + 1) ≤ |x / X| := by
    rw [abs_div, abs_of_pos hX, le_div_iff₀ hX]
    linarith
  have h2 : 2 * (m : ℝ) * (1 / (4 * (m : ℝ) + 1)) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h3 := one_add_mul_le_pow (a := -(1 / (4 * (m : ℝ) + 1))) (by linarith) (2 * m)
  rw [← sub_eq_add_neg] at h3
  have h4 := pow_le_pow_left₀ (sub_nonneg.2 h0) h1 (2 * m)
  rw [(even_two_mul m).pow_abs] at h4
  push_cast at h3
  rw [mainCurv]
  linarith

private theorem sub_le_mainFreq_sub {m : ℕ} {X : ℝ} (hX : 0 < X) {x y : ℝ} (hxy : x ≤ y) :
    y - x ≤ mainFreq m X y - mainFreq m X x := by
  simpa using mul_sub_le_image_sub_of_le_deriv (f := mainFreq m X) (C := 1)
    (fun z => (hasDerivAt_mainFreq hX z).differentiableAt)
    (fun z => by rw [(hasDerivAt_mainFreq hX z).deriv]; exact one_le_mainCurv m X z) hxy

/-! ### The integrals over the two arcs -/

/-- The integral over the main arc exceeds `√(2 * π)`, the modulus of the complete Fresnel integral,
by at most `140 / q ^ 2`. -/
private theorem norm_integral_main_le {q : ℕ} {X : ℝ} (hq : 2 ≤ q) (hX : (q : ℝ) ^ 12 ≤ X)
    (κ : ℝ) :
    ‖∫ x in -X..X, cexp ((mainPhase (q ^ 2) X x - κ * x : ℝ) * I)‖ ≤ √(2 * π) + 140 / q ^ 2 := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hX0 : 0 < X := lt_of_lt_of_le (by positivity) hX
  -- `ρ` is the length of the pieces cut at the ends and around a stationary point
  set ρ : ℝ := (q : ℝ) ^ 2 with hρ
  have hρ4 : 4 ≤ ρ := by rw [hρ]; nlinarith
  have hρ0 : 0 < ρ := by linarith
  have hρX : 2 * ρ * (4 * ρ + 1) ≤ X := by
    have h1 : (256 : ℝ) ≤ (q : ℝ) ^ 8 := by
      calc (256 : ℝ) = 2 ^ 8 := by norm_num
        _ ≤ (q : ℝ) ^ 8 := by gcongr
    rw [show (q : ℝ) ^ 12 = q ^ 8 * ρ ^ 2 by rw [hρ]; ring] at hX
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg ρ)]
  have hρX' : 2 * ρ ≤ X := by nlinarith
  set φ : ℝ → ℝ := fun x => mainPhase (q ^ 2) X x - κ * x with hφdef
  set g : ℝ → ℝ := fun x => mainFreq (q ^ 2) X x - κ with hgdef
  have hφ : ∀ x, HasDerivAt φ (g x) x := fun x => by
    simpa using (hasDerivAt_mainPhase x).fun_sub ((hasDerivAt_id' x).const_mul κ)
  have hg : ∀ x, HasDerivAt g (mainCurv (q ^ 2) X x) x := fun x =>
    (hasDerivAt_mainFreq hX0 x).sub_const κ
  have hg' : Continuous (mainCurv (q ^ 2) X) :=
    continuous_iff_continuousAt.2 fun x => (hasDerivAt_mainCurv x).continuousAt
  have hcurv0 : ∀ x, 0 ≤ mainCurv (q ^ 2) X x := fun x => zero_le_one.trans (one_le_mainCurv _ X x)
  have hmono : ∀ {x y}, x ≤ y → y - x ≤ g y - g x := fun hxy => by
    simpa [hgdef] using sub_le_mainFreq_sub (m := q ^ 2) hX0 hxy
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun x => (hφ x).continuousAt
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun x => (hg x).continuousAt
  have hI : ∀ u v, IntervalIntegrable (fun x : ℝ => cexp (φ x * I)) volume u v := fun u v =>
    (by fun_prop : Continuous fun x : ℝ => cexp (φ x * I)).intervalIntegrable u v
  have hend : ∀ x, X - 2 * ρ ≤ |x| → 17 ≤ mainCurv (q ^ 2) X x := fun x hx => by
    refine le_mainCurv_of_near_end hX0 (le_trans ?_ hx)
    push_cast
    rw [← hρ, mul_sub, mul_one, mul_one_div]
    exact sub_le_sub_left ((le_div_iff₀ (by positivity)).2 hρX) X
  -- left and right of a stationary point, at distance at least `ρ` from it
  have hleft : ∀ {u v : ℝ}, u ≤ v → g v ≤ -ρ → ‖∫ x in u..v, cexp (φ x * I)‖ ≤ 4 / ρ :=
    fun huv hv => norm_integral_cexp_le_of_le_abs_deriv huv hρ0 hφ hg hg' (fun x _ => hcurv0 x)
      fun x hx => le_trans (by linarith [hmono hx.2, hx.2]) (neg_le_abs _)
  have hright : ∀ {u v : ℝ}, u ≤ v → ρ ≤ g u → ‖∫ x in u..v, cexp (φ x * I)‖ ≤ 4 / ρ :=
    fun huv hu => norm_integral_cexp_le_of_le_abs_deriv huv hρ0 hφ hg hg' (fun x _ => hcurv0 x)
      fun x hx => le_trans (by linarith [hmono hx.1, hx.1]) (le_abs_self _)
  have h17 : 10 / √17 ≤ √(2 * π) := by
    rw [div_le_iff₀ (by positivity), ← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le (by nlinarith [Real.pi_gt_three])
  have hfar : 4 / ρ + 10 / √17 ≤ √(2 * π) + 140 / ρ := by
    have : 4 / ρ ≤ 140 / ρ := by gcongr; norm_num
    linarith
  change ‖∫ x in -X..X, cexp (φ x * I)‖ ≤ √(2 * π) + 140 / ρ
  rcases lt_or_ge (g (X - ρ)) 0 with hcase | hcase
  · -- there is no stationary point before `X - ρ`
    rw [← intervalIntegral.integral_add_adjacent_intervals (hI (-X) (X - 2 * ρ)) (hI _ X)]
    refine ((norm_add_le _ _).trans (add_le_add (hleft (by linarith) ?_) ?_)).trans hfar
    · linarith [hmono (by linarith : X - 2 * ρ ≤ X - ρ)]
    · exact norm_integral_cexp_le_of_le_second_deriv (by linarith) (by norm_num) hφ hg hg'
        fun x hx => hend x (hx.1.trans (le_abs_self x))
  rcases lt_or_ge 0 (g (-X + ρ)) with hcase' | hcase'
  · -- there is no stationary point after `-X + ρ`
    rw [← intervalIntegral.integral_add_adjacent_intervals (hI (-X) (-X + 2 * ρ)) (hI _ X),
      add_comm]
    refine ((norm_add_le _ _).trans (add_le_add (hright (by linarith) ?_) ?_)).trans hfar
    · linarith [hmono (by linarith : -X + ρ ≤ -X + 2 * ρ)]
    · exact norm_integral_cexp_le_of_le_second_deriv (by linarith) (by norm_num) hφ hg hg'
        fun x hx => hend x (le_trans (by linarith [hx.2]) (neg_le_abs x))
  obtain ⟨x₀, hx₀, hgx₀⟩ := intermediate_value_Icc (by linarith : -X + ρ ≤ X - ρ) hgc.continuousOn
    (⟨hcase', hcase⟩ : (0 : ℝ) ∈ Icc _ _)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI (-X) (x₀ - ρ)) (hI _ X),
    ← intervalIntegral.integral_add_adjacent_intervals (hI (x₀ - ρ) (x₀ + ρ)) (hI _ X)]
  have h1 := hleft (by linarith [hx₀.1] : -X ≤ x₀ - ρ)
    (by linarith [hmono (by linarith : x₀ - ρ ≤ x₀)])
  have h3 := hright (by linarith [hx₀.2] : x₀ + ρ ≤ X)
    (by linarith [hmono (by linarith : x₀ ≤ x₀ + ρ)])
  have h2 := norm_integral_cexp_le_near_stationary (s := 64 * ρ / X) hρ0 hφ hg
    (fun x => hasDerivAt_mainCurv x) hgx₀ (one_le_mainCurv _ _ _) fun x hx => by
      have h4 := abs_le.1 hx
      have h5 := abs_mainCurv_deriv_le (m := q ^ 2) hX0
        (⟨by linarith [h4.1, hx₀.1], by linarith [h4.2, hx₀.2]⟩ : x ∈ Icc (-X) X)
      push_cast at h5 ⊢
      exact h5
  have h6 : 2 * (64 * ρ / X) * ρ ^ 4 ≤ 128 / ρ := by
    rw [show 2 * (64 * ρ / X) * ρ ^ 4 = 128 * ρ ^ 5 / X by ring, div_le_div_iff₀ hX0 hρ0]
    have : ρ ^ 6 ≤ X := by rw [hρ, ← pow_mul]; exact hX
    nlinarith
  refine (norm_add_le _ _).trans ((add_le_add h1 ((norm_add_le _ _).trans
    (add_le_add (h2.trans (add_le_add le_rfl h6)) h3))).trans (le_of_eq ?_))
  ring

private theorem norm_integral_return_le {q : ℕ} {X : ℝ} (hq : 2 ≤ q) (hX : 0 < X) (κ : ℝ) :
    ‖∫ x in X..(X + 2 * X / q ^ 2), cexp ((returnPhase (q ^ 2) X x - κ * x : ℝ) * I)‖ ≤
      10 / q := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  set μ : ℝ := topFreq (q ^ 2) X * (q ^ 2 : ℕ) / X with hμ
  have hμq : (q : ℝ) ^ 2 ≤ μ := by
    rw [hμ, le_div_iff₀ hX]
    push_cast
    nlinarith [sq_nonneg (q : ℝ), le_topFreq (m := q ^ 2) hX]
  -- the opposite of the phase has positive second derivative
  have hφ : ∀ x, HasDerivAt (fun x => κ * x - returnPhase (q ^ 2) X x)
      (κ - (topFreq (q ^ 2) X - μ * (x - X))) x := fun x => by
    simpa using ((hasDerivAt_id' x).const_mul κ).fun_sub (hasDerivAt_returnPhase hX x)
  have hg : ∀ x, HasDerivAt (fun x => κ - (topFreq (q ^ 2) X - μ * (x - X))) μ x := fun x => by
    simpa using
      ((((hasDerivAt_id' x).sub_const X).const_mul μ).const_sub (topFreq (q ^ 2) X)).const_sub κ
  have h1 := norm_integral_cexp_le_of_le_second_deriv (a := X) (b := X + 2 * X / q ^ 2)
    (le_add_of_nonneg_right (by positivity)) (lt_of_lt_of_le (by positivity) hμq) hφ hg
    continuous_const fun x _ => le_rfl
  have h2 : ∫ x in X..(X + 2 * X / q ^ 2), cexp ((returnPhase (q ^ 2) X x - κ * x : ℝ) * I) =
      (starRingEnd ℂ) (∫ x in X..(X + 2 * X / q ^ 2),
        cexp ((κ * x - returnPhase (q ^ 2) X x : ℝ) * I)) := by
    rw [← intervalIntegral.intervalIntegral_conj]
    congr 1 with x
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, ← neg_mul,
      ← Complex.ofReal_neg, neg_sub]
  rw [h2, RCLike.norm_conj]
  exact h1.trans (div_le_div_of_nonneg_left (by norm_num) hq0 (Real.le_sqrt_of_sq_le hμq))

/-- At a frequency `κ` beyond `topFreq (q ^ 2) X` for which `exp (κ x i)` has the period of the
circle, the boundary terms of the two arcs cancel, and the integral decays like an inverse cube. -/
private theorem norm_integral_main_add_return_le {q : ℕ} {X κ : ℝ} (hq : 2 ≤ q) (hX : 0 < X)
    (hκ : topFreq (q ^ 2) X + X / q ^ 2 ≤ |κ|)
    (hper : cexp ((κ * (2 * X + 2 * X / q ^ 2) : ℝ) * I) = 1) :
    ‖(∫ x in -X..X, cexp ((mainPhase (q ^ 2) X x - κ * x : ℝ) * I)) +
        ∫ x in X..(X + 2 * X / q ^ 2), cexp ((returnPhase (q ^ 2) X x - κ * x : ℝ) * I)‖ ≤
      14000 * q ^ 4 / (|κ| - topFreq (q ^ 2) X) ^ 3 := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hYX := le_topFreq (m := q ^ 2) hX
  set Y := topFreq (q ^ 2) X with hYdef
  set ρ : ℝ := (q : ℝ) ^ 2 with hρ
  have hρ4 : 4 ≤ ρ := by rw [hρ]; nlinarith
  have hρ0 : 0 < ρ := by linarith
  have hY0 : 0 < Y := hX.trans_le hYX
  have hY5 : Y ≤ 5 * X := by
    have h1 : 32 / (2 * ((q ^ 2 : ℕ) : ℝ) + 1) ≤ 4 := by
      push_cast
      rw [← hρ, div_le_iff₀ (by positivity)]
      linarith
    rw [hYdef, topFreq]
    nlinarith
  set d := |κ| - Y with hd
  have hdX : X / ρ ≤ d := by linarith
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hdX
  have hXd : X / d ≤ ρ := (div_le_comm₀ hd0 hρ0).2 hdX
  have hdist : ∀ y ∈ Icc (-Y) Y, d ≤ |y - κ| := fun y hy => by
    have h1 := abs_sub_abs_le_abs_sub κ y
    rw [abs_sub_comm] at h1
    linarith [abs_le.2 hy]
  -- the main arc
  set φ : ℝ → ℝ := fun x => mainPhase (q ^ 2) X x - κ * x with hφdef
  have hφ : ∀ x, HasDerivAt φ (mainFreq (q ^ 2) X x - κ) x := fun x => by
    simpa using (hasDerivAt_mainPhase x).fun_sub ((hasDerivAt_id' x).const_mul κ)
  have hmain := norm_integral_cexp_sub_boundary_le (a := -X) (b := X) (d := d) (σ := 33)
    (s := 64 * ρ / X) (by linarith) hd0 hφ (fun x => (hasDerivAt_mainFreq hX x).sub_const κ)
    (fun x => hasDerivAt_mainCurv x) (by fun_prop)
    (fun x hx => hdist _ (by
      have h1 := sub_le_mainFreq_sub (m := q ^ 2) hX hx.1
      have h2 := sub_le_mainFreq_sub (m := q ^ 2) hX hx.2
      rw [mainFreq_neg_self hX] at h1
      rw [mainFreq_self hX] at h2
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩))
    (fun x hx => by
      rw [abs_of_nonneg (zero_le_one.trans (one_le_mainCurv _ _ _))]
      exact mainCurv_le hX hx)
    (fun x hx => by
      have := abs_mainCurv_deriv_le (m := q ^ 2) hX hx
      push_cast at this ⊢
      exact this)
  -- the return arc
  set μ : ℝ := Y * ρ / X with hμ
  have hμ0 : 0 < μ := by positivity
  have hμ5 : μ ≤ 5 * ρ := by
    rw [hμ, div_le_iff₀ hX]
    nlinarith
  have hψ : ∀ x, HasDerivAt (fun x => returnPhase (q ^ 2) X x - κ * x)
      (Y - μ * (x - X) - κ) x := fun x => by
    refine ((hasDerivAt_returnPhase hX x).fun_sub ((hasDerivAt_id' x).const_mul κ)).congr_deriv ?_
    push_cast
    rw [mul_one]
  have hret := norm_integral_cexp_sub_boundary_le (a := X) (b := X + 2 * X / ρ) (d := d)
    (σ := 5 * ρ) (s := 0) (le_add_of_nonneg_right (by positivity)) hd0 hψ
    (fun x => by
      simpa using ((((hasDerivAt_id' x).sub_const X).const_mul μ).const_sub Y).sub_const κ)
    (fun x => hasDerivAt_const x (-μ)) continuous_const
    (fun x hx => hdist _ (by
      have h1 : μ * (x - X) ≤ 2 * Y := by
        calc μ * (x - X) ≤ μ * (2 * X / ρ) :=
              mul_le_mul_of_nonneg_left (by linarith [hx.2]) hμ0.le
          _ = 2 * Y := by rw [hμ]; field_simp
      have h2 : 0 ≤ μ * (x - X) := mul_nonneg hμ0.le (by linarith [hx.1])
      exact ⟨by linarith, by linarith⟩))
    (fun x _ => by rwa [abs_neg, abs_of_pos hμ0])
    (fun x _ => by simp)
  -- the boundary terms cancel
  have e1 : returnPhase (q ^ 2) X (X + 2 * X / ρ) = mainPhase (q ^ 2) X X := by
    have := returnPhase_end (m := q ^ 2) (by positivity) X
    push_cast at this
    exact this
  have e2 : Y - μ * (X + 2 * X / ρ - X) - κ = -Y - κ := by
    rw [hμ]
    field_simp
    ring
  have e3 : cexp ((mainPhase (q ^ 2) X X - κ * (X + 2 * X / ρ) : ℝ) * I) = cexp (φ (-X) * I) := by
    have h1 : φ (-X) = mainPhase (q ^ 2) X X - κ * (X + 2 * X / ρ) +
        κ * (2 * X + 2 * X / ρ) := by
      simp only [hφdef]
      rw [mainPhase_neg_self]
      ring
    rw [h1, Complex.ofReal_add, add_mul, Complex.exp_add, hper, mul_one]
  rw [mainFreq_self hX, mainFreq_neg_self hX, ← hYdef] at hmain
  rw [e1, e2, e3, returnPhase_self, sub_self, mul_zero, sub_zero] at hret
  have hsum : ∀ A B u v : ℂ, A + B = A - (u - v) + (B - (v - u)) := fun _ _ _ _ => by ring
  change ‖(∫ x in -X..X, cexp (φ x * I)) +
    ∫ x in X..(X + 2 * X / ρ), cexp ((returnPhase (q ^ 2) X x - κ * x : ℝ) * I)‖ ≤ _
  rw [hsum]
  refine ((norm_add_le _ _).trans (add_le_add hmain hret)).trans ?_
  have h1 : 2 * 33 / d ^ 3 + (X - -X) * (64 * ρ / X / d ^ 3 + 3 * 33 ^ 2 / d ^ 4) +
      (2 * (5 * ρ) / d ^ 3 + (X + 2 * X / ρ - X) * (0 / d ^ 3 + 3 * (5 * ρ) ^ 2 / d ^ 4)) =
      (66 + 138 * ρ + (6534 + 150 * ρ) * (X / d)) / d ^ 3 := by
    field_simp
    ring
  rw [h1, show (q : ℝ) ^ 4 = ρ ^ 2 by rw [hρ]; ring]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hXd (by positivity : 0 ≤ 6534 + 150 * ρ)]

/-! ### The function on the circle and its Fourier coefficients -/

/-- The function of modulus one with phase `mainPhase` on the main arc and `returnPhase` on the
return arc. -/
private noncomputable def circleFun (q : ℕ) (X x : ℝ) : ℂ :=
  if x ≤ X then cexp (mainPhase (q ^ 2) X x * I) else cexp (returnPhase (q ^ 2) X x * I)

private theorem norm_circleFun (q : ℕ) (X x : ℝ) : ‖circleFun q X x‖ = 1 := by
  simp only [circleFun, apply_ite norm, Complex.norm_exp_ofReal_mul_I, ite_self]

private theorem continuous_circleFun (q : ℕ) (X : ℝ) : Continuous (circleFun q X) := by
  have h1 : Continuous fun x : ℝ => cexp (mainPhase (q ^ 2) X x * I) := by
    unfold mainPhase
    fun_prop
  have h2 : Continuous fun x : ℝ => cexp (returnPhase (q ^ 2) X x * I) := by
    unfold returnPhase
    fun_prop
  refine h1.if_le h2 continuous_id continuous_const fun x hx => ?_
  rw [show x = X from hx, returnPhase_self]

private theorem circleFun_neg_eq {q : ℕ} {X : ℝ} (hq : 2 ≤ q) (hX : 0 < X) :
    circleFun q X (-X) = circleFun q X (-X + (2 * X + 2 * X / q ^ 2)) := by
  have h1 : 0 < 2 * X / (q : ℝ) ^ 2 := by positivity
  have h2 : ¬ -X + (2 * X + 2 * X / (q : ℝ) ^ 2) ≤ X := by linarith
  have h3 : -X ≤ X := by linarith
  have h4 := returnPhase_end (m := q ^ 2) (by positivity) X
  push_cast at h4
  simp only [circleFun, h2, h3, ↓reduceIte]
  rw [show -X + (2 * X + 2 * X / (q : ℝ) ^ 2) = X + 2 * X / q ^ 2 by ring, h4, mainPhase_neg_self]

private theorem fourierCoeff_circleFun {q : ℕ} {X T : ℝ} [hT : Fact (0 < T)] (hX : 0 < X)
    (hTX : T = 2 * X + 2 * X / (q : ℝ) ^ 2) (j : ℤ) :
    fourierCoeff (AddCircle.liftIco T (-X) (circleFun q X)) j = ((1 / T : ℝ) : ℂ) *
      ((∫ x in -X..X, cexp ((mainPhase (q ^ 2) X x - 2 * π * j / T * x : ℝ) * I)) +
        ∫ x in X..(X + 2 * X / q ^ 2),
          cexp ((returnPhase (q ^ 2) X x - 2 * π * j / T * x : ℝ) * I)) := by
  have h1 : 0 ≤ 2 * X / (q : ℝ) ^ 2 := by positivity
  have hcont : Continuous fun x : ℝ => cexp ((-(2 * π * j / T * x) : ℝ) * I) * circleFun q X x :=
    (by fun_prop : Continuous fun x : ℝ => cexp ((-(2 * π * j / T * x) : ℝ) * I)).mul
      (continuous_circleFun q X)
  have h2 : -X + T - -X = T := by ring
  have h3 : ∀ x : ℝ, fourier (-j) (x : AddCircle (-X + T - -X)) • circleFun q X x =
      cexp ((-(2 * π * j / T * x) : ℝ) * I) * circleFun q X x := fun x => by
    rw [fourier_coe_apply, smul_eq_mul, h2]
    congr 2
    push_cast
    ring
  have hexp : ∀ u v : ℝ, cexp ((-u : ℝ) * I) * cexp (v * I) = cexp ((v - u : ℝ) * I) :=
    fun u v => by
      rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, neg_add_eq_sub]
  rw [fourierCoeff_liftIco_eq, fourierCoeffOn_eq_integral,
    intervalIntegral.integral_congr fun x _ => h3 x, h2, Complex.real_smul,
    show -X + T = X + 2 * X / (q : ℝ) ^ 2 by rw [hTX]; ring,
    ← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (-X) X)
      (hcont.intervalIntegrable X _)]
  congr 2 <;> refine intervalIntegral.integral_congr fun x hx => ?_ <;>
    rw [uIcc_of_le (by linarith)] at hx
  · simp only [circleFun, hx.2, ↓reduceIte, hexp]
  · have h4 : circleFun q X x = cexp (returnPhase (q ^ 2) X x * I) := by
      rcases hx.1.eq_or_lt with h | h
      · simp only [circleFun, ← h, le_refl, ↓reduceIte, returnPhase_self]
      · simp only [circleFun, not_le.2 h, ↓reduceIte]
    simp only [h4, hexp]

/-! ### Truncating a Fourier series -/

/-- A sum over the integers with a telescoping majorant. -/
private theorem exists_hasSum_int_le {f : ℤ → ℝ} {H : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j)
    (hH : ∀ i, 0 ≤ H i) (h : ∀ j : ℤ, f j ≤ H j.natAbs - H (j.natAbs + 1)) :
    ∃ a, HasSum f a ∧ a ≤ H 0 + H 1 := by
  have h1 : ∀ N, ∑ i ∈ Finset.range N, f (i : ℤ) ≤ H 0 := fun N => by
    calc ∑ i ∈ Finset.range N, f (i : ℤ) ≤ ∑ i ∈ Finset.range N, (H i - H (i + 1)) :=
          Finset.sum_le_sum fun i _ => h i
      _ = H 0 - H N := Finset.sum_range_sub' H N
      _ ≤ H 0 := sub_le_self _ (hH N)
  have h2 : ∀ N, ∑ i ∈ Finset.range N, f (-((i : ℤ) + 1)) ≤ H 1 := fun N => by
    calc ∑ i ∈ Finset.range N, f (-((i : ℤ) + 1)) ≤
          ∑ i ∈ Finset.range N, (H (i + 1) - H (i + 1 + 1)) :=
          Finset.sum_le_sum fun i _ => by
            have h3 := h (-((i : ℤ) + 1))
            rwa [show (-((i : ℤ) + 1)).natAbs = i + 1 by omega] at h3
      _ = H 1 - H (N + 1) := Finset.sum_range_sub' (fun i => H (i + 1)) N
      _ ≤ H 1 := sub_le_self _ (hH (N + 1))
  exact ⟨_, HasSum.of_nat_of_neg_add_one (summable_of_sum_range_le (fun i => hf _) h1).hasSum
    (summable_of_sum_range_le (fun i => hf _) h2).hasSum,
    add_le_add (Real.tsum_le_of_sum_range_le (fun i => hf _) h1)
      (Real.tsum_le_of_sum_range_le (fun i => hf _) h2)⟩

private theorem hasSum_ite_mem {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (s : Finset ℤ) (g : ℤ → E) :
    HasSum (fun j => if j ∈ s then g j else 0) (∑ j ∈ s, g j) := by
  have h : HasSum (fun j => if j ∈ s then g j else 0) (∑ j ∈ s, if j ∈ s then g j else 0) :=
    hasSum_sum_of_ne_finset_zero fun j hj => by simp [hj]
  rwa [Finset.sum_ite_mem, Finset.inter_self] at h

/-- If the Fourier coefficients of a function of modulus one, other than `n + 1` central ones, have
a small sum, the central ones give a flat polynomial and carry almost all of the mass. -/
private theorem fourier_truncation {T : ℝ} [hT : Fact (0 < T)] (F : C(AddCircle T, ℂ))
    (hF : ∀ x, ‖F x‖ = 1) {n : ℕ} {H : ℕ → ℝ} (hH0 : ∀ i, 0 ≤ H i) (hanti : ∀ i, H (i + 1) ≤ H i)
    (hH : ∀ j : ℤ, ((n : ℝ) + 1) / 2 ≤ |(j : ℝ)| →
      ‖fourierCoeff F j‖ ≤ H j.natAbs - H (j.natAbs + 1)) :
    1 - (H 0 + H 1) ≤ ∑ k : Fin (n + 1), ‖fourierCoeff F ((k : ℕ) - (n / 2 : ℕ) : ℤ)‖ ^ 2 ∧
      ∀ z : ℂ, ‖z‖ = 1 →
        |‖∑ k : Fin (n + 1), fourierCoeff F ((k : ℕ) - (n / 2 : ℕ) : ℤ) * z ^ (k : ℕ)‖ - 1| ≤
          H 0 + H 1 := by
  classical
  let e : Fin (n + 1) → ℤ := fun k => ((k : ℕ) - (n / 2 : ℕ) : ℤ)
  have he : Function.Injective e := fun k l hkl => by
    simp only [e] at hkl
    exact Fin.ext (by omega)
  let s : Finset ℤ := Finset.univ.image e
  have hs : ∀ j : ℤ, j ∉ s → ((n : ℝ) + 1) / 2 ≤ |(j : ℝ)| := by
    intro j hj
    have h1 : j < -(n / 2 : ℕ) ∨ (n : ℤ) - (n / 2 : ℕ) < j := by
      by_contra hcon
      push Not at hcon
      refine hj (Finset.mem_image.2 ⟨⟨(j + (n / 2 : ℕ)).toNat, by omega⟩, Finset.mem_univ _, ?_⟩)
      simp only [e]
      omega
    have h2 : (n : ℤ) + 1 ≤ 2 * |j| := by
      rcases h1 with h1 | h1
      · rw [abs_of_neg (by omega)]
        omega
      · rw [abs_of_pos (by omega)]
        omega
    have h3 : ((n : ℝ) + 1) ≤ 2 * |(j : ℝ)| := by exact_mod_cast h2
    linarith
  -- the coefficients left out
  let f : ℤ → ℝ := fun j => if j ∈ s then 0 else ‖fourierCoeff F j‖
  obtain ⟨a, ha, haH⟩ := exists_hasSum_int_le (f := f)
    (fun j => by simp only [f]; split_ifs <;> simp) hH0 fun j => by
      simp only [f]
      split_ifs with hj
      · exact sub_nonneg.2 (hanti _)
      · exact hH j (hs j hj)
  have hsummable : Summable (fourierCoeff F) := by
    refine Summable.of_norm ((ha.summable.add (hasSum_ite_mem s fun j =>
      ‖fourierCoeff F j‖).summable).of_nonneg_of_le (fun _ => norm_nonneg _) fun j => ?_)
    simp only [f]
    split_ifs <;> simp
  constructor
  · -- Parseval's identity
    have h1 : HasSum (fun j => ‖fourierCoeff F j‖ ^ 2) 1 := by
      have h2 := hasSum_sq_fourierCoeff (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ F)
      simp_rw [fourierCoeff_toLp] at h2
      convert h2 using 1
      have h3 : (fun x => ‖(ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ F) x‖ ^ 2)
          =ᵐ[AddCircle.haarAddCircle] fun _ : AddCircle T => (1 : ℝ) := by
        filter_upwards [ContinuousMap.coeFn_toLp (E := ℂ) (𝕜 := ℂ) (p := 2)
          AddCircle.haarAddCircle F] with x hx
        rw [hx, hF, one_pow]
      rw [integral_congr_ae h3]
      simp
    have h2 : 1 - ∑ j ∈ s, ‖fourierCoeff F j‖ ^ 2 ≤ a := by
      refine hasSum_le (fun j => ?_)
        (h1.sub (hasSum_ite_mem s fun j => ‖fourierCoeff F j‖ ^ 2)) ha
      simp only [f]
      split_ifs
      · simp
      · rw [sub_zero]
        have h3 := le_hasSum h1 j fun _ _ => sq_nonneg _
        have h4 := (sq_le_one_iff₀ (norm_nonneg _)).1 h3
        exact pow_le_of_le_one (norm_nonneg _) h4 two_ne_zero
    rw [Finset.sum_image fun k _ l _ h => he h] at h2
    linarith
  · intro z hz
    have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero)
    obtain ⟨x, hx⟩ := (AddCircle.homeomorphCircle hT.out.ne').surjective
      ⟨z, mem_sphere_zero_iff_norm.2 hz⟩
    rw [AddCircle.homeomorphCircle_apply] at hx
    have hx' : (AddCircle.toCircle x : ℂ) = z := congrArg Subtype.val hx
    have hfour : ∀ j : ℤ, fourier j x = z ^ j := fun j => by
      rw [fourier_apply, AddCircle.toCircle_zsmul, Circle.coe_zpow, hx']
    have h1 := ((has_pointwise_sum_fourier_series_of_summable hsummable x).sub
      (hasSum_ite_mem s fun j => fourierCoeff F j • fourier j x)).norm_le_of_bounded ha fun j => by
        simp only [f]
        split_ifs
        · simp
        · rw [sub_zero, norm_smul, hfour, norm_zpow, hz, one_zpow, mul_one]
    have h2 : ∑ k, fourierCoeff F (e k) * z ^ (k : ℕ) =
        z ^ (n / 2) * ∑ j ∈ s, fourierCoeff F j • fourier j x := by
      rw [Finset.sum_image fun k _ l _ h => he h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h3 : z ^ (k : ℕ) = z ^ (n / 2) * z ^ (e k) := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hz0]
        congr 1
        simp only [e]
        ring
      rw [hfour, smul_eq_mul, h3]
      ring
    change |‖∑ k, fourierCoeff F (e k) * z ^ (k : ℕ)‖ - 1| ≤ H 0 + H 1
    rw [h2, norm_mul, norm_pow, hz, one_pow, one_mul, ← hF x]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [norm_sub_rev]
    exact h1.trans haH

/-! ### Choosing the parameters -/

/-- The length `X` for which the `n + 1` central frequencies reach `X / q ^ 2` beyond
`topFreq (q ^ 2) X`. -/
private theorem exists_length {q n : ℕ} (hq : 1000 ≤ q) (hn : 17 * q ^ 24 ≤ n + 1) :
    ∃ X : ℝ, (q : ℝ) ^ 12 ≤ X ∧
      (2 * X + 2 * X / (q : ℝ) ^ 2) * (topFreq (q ^ 2) X + X / (q : ℝ) ^ 2) = π * ((n : ℝ) + 1) ∧
      (2 * X + 2 * X / (q : ℝ) ^ 2) ^ 2 ≤ 2 * π * ((n : ℝ) + 1) ∧
      2 * π * ((n : ℝ) + 1) * (1 - 1 / q) ≤ (2 * X + 2 * X / (q : ℝ) ^ 2) ^ 2 := by
  have hq' : (1000 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hn' : 17 * (q : ℝ) ^ 24 ≤ (n : ℝ) + 1 := by exact_mod_cast hn
  have hπ := Real.pi_gt_three
  set a : ℝ := 1 / (q : ℝ) ^ 2 with ha
  set b : ℝ := 32 / (2 * (q : ℝ) ^ 2 + 1) with hb
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  have ha1 : a ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hbq : b ≤ 1 / q := by
    rw [hb, div_le_div_iff₀ (by positivity) hq0]
    nlinarith
  have hq1 : 1 / (q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  set c : ℝ := π * ((n : ℝ) + 1) / (2 * (1 + a) * (1 + b + a)) with hc
  have hsq : √c ^ 2 = c := Real.sq_sqrt (by positivity)
  have hT : 2 * √c + 2 * √c / (q : ℝ) ^ 2 = 2 * √c * (1 + a) := by rw [ha]; ring
  have hT2 : (2 * √c * (1 + a)) ^ 2 = 2 * π * ((n : ℝ) + 1) * ((1 + a) / (1 + b + a)) := by
    rw [mul_pow, mul_pow, hsq, hc]
    field_simp
  refine ⟨√c, ?_, ?_, ?_, ?_⟩
  · refine Real.le_sqrt_of_sq_le ?_
    rw [← pow_mul, hc, le_div_iff₀ (by positivity)]
    calc (q : ℝ) ^ 24 * (2 * (1 + a) * (1 + b + a)) ≤ (q : ℝ) ^ 24 * 6 := by
          gcongr
          nlinarith
      _ ≤ 3 * (17 * (q : ℝ) ^ 24) := by linarith [pow_pos hq0 24]
      _ ≤ π * ((n : ℝ) + 1) := by gcongr
  · have h1 : topFreq (q ^ 2) √c + √c / (q : ℝ) ^ 2 = √c * (1 + b + a) := by
      rw [topFreq, hb, ha]
      push_cast
      ring
    rw [hT, h1, show 2 * √c * (1 + a) * (√c * (1 + b + a)) =
      √c ^ 2 * (2 * (1 + a) * (1 + b + a)) by ring, hsq, hc]
    field_simp
  · rw [hT, hT2]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  · rw [hT, hT2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_pos hb0 ha0, mul_pos hb0 hb0]

/-- The factor that brings the coefficients into the unit disc is close to `√N`. -/
private theorem amplitude_bounds {q N T : ℝ} (hq : 1000 ≤ q) (hN : 0 < N) (hT : 0 < T)
    (h1 : T ^ 2 ≤ 2 * π * N) (h2 : 2 * π * N * (1 - 1 / q) ≤ T ^ 2) :
    T / (√(2 * π) + 150 / q) ≤ √N ∧ √N * (1 - 121 / q) ≤ T / (√(2 * π) + 150 / q) ∧
      N * (1 - 121 / q) ≤ (T / (√(2 * π) + 150 / q)) ^ 2 := by
  have hq0 : 0 < q := by linarith
  set r := √(2 * π) with hr
  have hr2 : r ^ 2 = 2 * π := Real.sq_sqrt (by positivity)
  have hr25 : (5 / 2 : ℝ) ≤ r := Real.le_sqrt_of_sq_le (by norm_num; linarith [Real.pi_gt_d2])
  have hr0 : 0 < r := by linarith
  have hq121 : 121 / q ≤ 1 := by rw [div_le_one hq0]; linarith
  have hsq : N * (1 - 121 / q) ≤ (T / (r + 150 / q)) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    refine le_trans ?_ h2
    have h3 : (r + 150 / q) ^ 2 ≤ r ^ 2 * (1 + 60 * (1 / q)) ^ 2 := by
      rw [← mul_pow]
      gcongr
      have : 0 ≤ 1 / q := by positivity
      rw [show 150 / q = 150 * (1 / q) by ring]
      nlinarith
    have h4 : (1 - 121 / q) * (1 + 60 * (1 / q)) ^ 2 ≤ 1 - 1 / q := by
      have h5 : 0 ≤ 1 / q := by positivity
      rw [show 121 / q = 121 * (1 / q) by ring]
      nlinarith [mul_nonneg h5 h5, mul_nonneg (mul_nonneg h5 h5) h5]
    calc N * (1 - 121 / q) * (r + 150 / q) ^ 2
        ≤ N * (1 - 121 / q) * (r ^ 2 * (1 + 60 * (1 / q)) ^ 2) :=
          mul_le_mul_of_nonneg_left h3 (mul_nonneg hN.le (sub_nonneg.2 hq121))
      _ = r ^ 2 * N * ((1 - 121 / q) * (1 + 60 * (1 / q)) ^ 2) := by ring
      _ ≤ 2 * π * N * (1 - 1 / q) := by rw [hr2]; gcongr
  refine ⟨Real.le_sqrt_of_sq_le ?_, ?_, hsq⟩
  · rw [div_pow, div_le_iff₀ (by positivity)]
    have h3 : r ^ 2 ≤ (r + 150 / q) ^ 2 := by
      gcongr
      exact le_add_of_nonneg_right (by positivity)
    rw [hr2] at h3
    nlinarith
  · refine le_of_sq_le_sq (le_trans ?_ hsq) (by positivity)
    rw [mul_pow, Real.sq_sqrt hN.le]
    refine mul_le_mul_of_nonneg_left ?_ hN.le
    exact pow_le_of_le_one (sub_nonneg.2 hq121) (sub_le_self _ (by positivity)) two_ne_zero

/-- `E / w ^ 3` is at most the decrease of `w ↦ 2 * E / (D * δ) / w` from `w` to `w + δ`. -/
private theorem div_cube_le_sub {E D δ w : ℝ} (hE : 0 ≤ E) (hD : 0 < D) (hδ : 0 < δ) (hδD : δ ≤ D)
    (hw : D ≤ w) : E / w ^ 3 ≤ 2 * E / (D * δ) / w - 2 * E / (D * δ) / (w + δ) := by
  have hw0 : 0 < w := hD.trans_le hw
  have h1 : 2 * E / (D * δ) / w - 2 * E / (D * δ) / (w + δ) = 2 * E / (D * w * (w + δ)) := by
    field_simp
    ring
  rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : D * (w + δ) ≤ 2 * w ^ 2 := by nlinarith
  calc E * (D * w * (w + δ)) = E * w * (D * (w + δ)) := by ring
    _ ≤ E * w * (2 * w ^ 2) := by gcongr
    _ = 2 * E * w ^ 3 := by ring

theorem exists_flat_polynomial {q n : ℕ} (hq : 1000 ≤ q) (hn : 17 * q ^ 24 ≤ n + 1) :
    ∃ c : Fin (n + 1) → ℂ, (∀ k, ‖c k‖ ≤ 1) ∧
      ∑ k, (1 - ‖c k‖ ^ 2) ≤ 200 * ((n : ℝ) + 1) / q ∧
      ∀ z : ℂ, ‖z‖ = 1 →
        |‖∑ k, c k * z ^ (k : ℕ)‖ - √((n : ℝ) + 1)| ≤ 200 * √((n : ℝ) + 1) / q := by
  obtain ⟨X, hqX, hTY, hT1, hT2⟩ := exists_length hq hn
  have hq2 : 2 ≤ q := by omega
  have hq' : (1000 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hX0 : 0 < X := lt_of_lt_of_le (by positivity) hqX
  set T : ℝ := 2 * X + 2 * X / (q : ℝ) ^ 2 with hTdef
  have hXT : 2 * X ≤ T := le_add_of_nonneg_right (by positivity)
  have hT0 : 0 < T := by linarith
  have hTfact : Fact (0 < T) := ⟨hT0⟩
  let F : C(AddCircle T, ℂ) := ⟨AddCircle.liftIco T (-X) (circleFun q X),
    AddCircle.liftIco_continuous (circleFun_neg_eq hq2 hX0) (continuous_circleFun q X).continuousOn⟩
  have hF : ∀ x, ‖F x‖ = 1 := fun x => norm_circleFun q X _
  set Y := topFreq (q ^ 2) X with hY
  set D : ℝ := X / (q : ℝ) ^ 2 with hD
  have hD0 : 0 < D := by positivity
  -- the distance between consecutive frequencies
  set δ : ℝ := 2 * π / T with hδ
  have hδ0 : 0 < δ := by positivity
  have hδN : δ * (((n : ℝ) + 1) / 2) = Y + D := by
    rw [hδ, div_mul_eq_mul_div, div_eq_iff hT0.ne', mul_comm (Y + D) T, hTY]
    ring
  have hδD : δ ≤ D := by
    have h1 : (q : ℝ) ^ 2 * 4 ≤ X := by
      refine le_trans ?_ hqX
      calc (q : ℝ) ^ 2 * 4 ≤ (q : ℝ) ^ 2 * (q : ℝ) ^ 10 := by
            gcongr
            exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hq' 10)
        _ = (q : ℝ) ^ 12 := by ring
    rw [hδ, hD, div_le_div_iff₀ hT0 (by positivity)]
    calc 2 * π * (q : ℝ) ^ 2 ≤ 2 * ((q : ℝ) ^ 2 * 4) * 1 := by nlinarith [Real.pi_le_four]
      _ ≤ 2 * X * X := by gcongr; nlinarith
      _ ≤ X * T := by nlinarith
  have hcoeff : ∀ j : ℤ, fourierCoeff F j = _ := fourierCoeff_circleFun hX0 hTdef
  have hsharp : ∀ j : ℤ, ‖fourierCoeff F j‖ ≤ (√(2 * π) + 150 / q) / T := fun j => by
    rw [hcoeff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div,
      inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans ((add_le_add
      (norm_integral_main_le hq2 hqX _) (norm_integral_return_le hq2 hX0 _)).trans ?_)) hT0.le
    have h1 : 140 / (q : ℝ) ^ 2 ≤ 140 / q := by
      gcongr
      nlinarith
    calc √(2 * π) + 140 / (q : ℝ) ^ 2 + 10 / q ≤ √(2 * π) + 140 / q + 10 / q := by gcongr
      _ = √(2 * π) + 150 / q := by ring
  -- a telescoping majorant of the coefficients left out
  set E : ℝ := 14000 * (q : ℝ) ^ 4 / T with hE
  have hE0 : 0 < E := by positivity
  let u : ℕ → ℝ := fun i => D + δ * max 0 ((i : ℝ) - ((n : ℝ) + 1) / 2)
  have huD : ∀ i, D ≤ u i := fun i => le_add_of_nonneg_right (by positivity)
  let H : ℕ → ℝ := fun i => 2 * E / (D * δ) / u i
  have hH0 : ∀ i, 0 ≤ H i := fun i => div_nonneg (by positivity) (hD0.trans_le (huD i)).le
  have hanti : ∀ i, H (i + 1) ≤ H i := fun i => by
    refine div_le_div_of_nonneg_left (by positivity) (hD0.trans_le (huD i)) ?_
    simp only [u]
    gcongr
    simp
  have hH : ∀ j : ℤ, ((n : ℝ) + 1) / 2 ≤ |(j : ℝ)| →
      ‖fourierCoeff F j‖ ≤ H j.natAbs - H (j.natAbs + 1) := by
    intro j hj
    have hjc : ((j.natAbs : ℕ) : ℝ) = |(j : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    have hu1 : |2 * π * j / T| - Y = u j.natAbs := by
      rw [show 2 * π * (j : ℝ) / T = δ * j by rw [hδ]; ring, abs_mul, abs_of_pos hδ0]
      simp only [u]
      rw [hjc, max_eq_right (sub_nonneg.2 hj), mul_sub, hδN]
      ring
    have hu2 : u (j.natAbs + 1) = u j.natAbs + δ := by
      simp only [u]
      push_cast
      rw [hjc, max_eq_right (sub_nonneg.2 hj), max_eq_right (by linarith)]
      ring
    have hfar := norm_integral_main_add_return_le (q := q) (X := X) (κ := 2 * π * j / T) hq2 hX0
      (by linarith [huD j.natAbs]) (by
        rw [← hTdef, div_mul_cancel₀ _ hT0.ne']
        push_cast
        rw [show 2 * (π : ℂ) * j * I = j * (2 * π * I) by ring]
        exact Complex.exp_int_mul_two_pi_mul_I j)
    rw [← hY, hu1] at hfar
    simp only [H]
    rw [hu2]
    refine le_trans ?_ (div_cube_le_sub hE0.le hD0 hδ0 hδD (huD _))
    rw [hcoeff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left hfar (by positivity)).trans (le_of_eq ?_)
    rw [hE]
    ring
  set τ : ℝ := H 0 + H 1 with hτ
  have hτ0 : 0 ≤ τ := add_nonneg (hH0 0) (hH0 1)
  have hτq : τ ≤ 1 / q := by
    have h1 : ∀ i, H i ≤ 2 * E / (D * δ) / D := fun i =>
      div_le_div_of_nonneg_left (by positivity) hD0 (huD i)
    refine (add_le_add (h1 0) (h1 1)).trans ?_
    have h2 : 2 * E / (D * δ) / D + 2 * E / (D * δ) / D = 28000 * (q : ℝ) ^ 8 / (π * X ^ 2) := by
      rw [hE, hD, hδ]
      field_simp
      norm_num
    rw [h2, div_le_div_iff₀ (by positivity) hq0, one_mul]
    calc 28000 * (q : ℝ) ^ 8 * q ≤ (q : ℝ) ^ 15 * (q : ℝ) ^ 8 * q := by
          gcongr
          exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hq' 15)
      _ = 1 * ((q : ℝ) ^ 12) ^ 2 := by ring
      _ ≤ π * X ^ 2 := by gcongr; linarith [Real.pi_gt_three]
  obtain ⟨hpars, hflat⟩ := fourier_truncation F hF hH0 hanti hH
  rw [← hτ] at hpars hflat
  -- rescale
  obtain ⟨hA1, hA2, hA3⟩ := amplitude_bounds hq' hN hT0 hT1 hT2
  set A : ℝ := T / (√(2 * π) + 150 / q) with hA
  have hA0 : 0 < A := by positivity
  have hnorm : ∀ w : ℂ, ‖(A : ℂ) * w‖ = A * ‖w‖ := fun w => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hA0.le]
  refine ⟨fun k => A * fourierCoeff F ((k : ℕ) - (n / 2 : ℕ) : ℤ), fun k => ?_, ?_, fun z hz => ?_⟩
  · rw [hnorm]
    refine (mul_le_mul_of_nonneg_left (hsharp _) hA0.le).trans (le_of_eq ?_)
    rw [hA]
    field_simp
  · simp only [hnorm, mul_pow]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add_one]
    have h1 := mul_le_mul_of_nonneg_left hpars (sq_nonneg A)
    have h2 : A ^ 2 ≤ (n : ℝ) + 1 := by
      rw [← Real.sq_sqrt hN.le]
      gcongr
    have h3 : A ^ 2 * τ ≤ ((n : ℝ) + 1) * (1 / q) := mul_le_mul h2 hτq hτ0 hN.le
    have h4 : 0 ≤ ((n : ℝ) + 1) / q := by positivity
    rw [show 200 * ((n : ℝ) + 1) / q = ((n : ℝ) + 1) * (121 / q) + ((n : ℝ) + 1) * (1 / q) +
      78 * (((n : ℝ) + 1) / q) by ring]
    linarith
  · simp only [mul_assoc]
    rw [← Finset.mul_sum, hnorm]
    set S := ‖∑ k : Fin (n + 1), fourierCoeff F ((k : ℕ) - (n / 2 : ℕ) : ℤ) * z ^ (k : ℕ)‖ with hS
    have h1 : |A * (S - 1)| ≤ √((n : ℝ) + 1) * (1 / q) := by
      rw [abs_mul, abs_of_pos hA0]
      exact mul_le_mul hA1 ((hflat z hz).trans hτq) (abs_nonneg _) (Real.sqrt_nonneg _)
    have h2 : |A - √((n : ℝ) + 1)| ≤ √((n : ℝ) + 1) * (121 / q) := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hA1)]
      linarith
    rw [show A * S - √((n : ℝ) + 1) = A * (S - 1) + (A - √((n : ℝ) + 1)) by ring]
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    have h3 : 0 ≤ √((n : ℝ) + 1) / q := by positivity
    rw [show 200 * √((n : ℝ) + 1) / q = √((n : ℝ) + 1) * (1 / q) + √((n : ℝ) + 1) * (121 / q) +
      78 * (√((n : ℝ) + 1) / q) by ring]
    linarith

end MathlibExt.Analysis.UltraflatPolynomials
