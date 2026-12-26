/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import MathlibExt.NumberTheory.SchinzelZassenhaus.Defs

@[expose] public section

/-! # A positive semidefinite matrix on the circle (Dubinin's inequality, discrete core)

For `m` distinct angles and `ξ > 0`, the Hermitian form with matrix
`∑_{n ≥ 1} cos (n (θ_k - θ_l)) / (n² + ξ²)` dominates `(∑_{l ≥ 1} 1/((l m)² + ξ²)) |∑ c_k|²`.

The proof writes the matrix in closed form as a hyperbolic kernel
(`CirclePSD.cosSeries_eq`), sorts the angles around the circle, and applies the discrete
bound `CirclePSD.sorted_bound`; equality holds for equally spaced angles.
-/

/-! ### A cosine series in closed form

For `ξ > 0` and `0 ≤ x ≤ 2π`,
`∑_{n ≥ 1} cos (n x) / (n² + ξ²) = π cosh (ξ (π - x)) / (2 ξ sinh (π ξ)) - 1 / (2 ξ²)`.
The proof computes the Fourier coefficients of the `2π`-periodic function equal to
`cosh (ξ (π - x))` on `[0, 2π)` and uses pointwise convergence of an absolutely summable
Fourier series. As a consequence the matrix `∑_{n ≥ 1} cos (n (x_k - x_l)) / (n² + ξ²)` is
positive semidefinite and has an explicit hyperbolic form.
-/

namespace MathlibExt.NumberTheory.SchinzelZassenhaus.CirclePSD

open Real

local instance factTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- An explicit antiderivative of `exp (-i n x) cosh (ξ (π - x))`. -/
private theorem hasDerivAt_antideriv (ξ : ℝ) (n : ℤ) (x : ℝ) (hξ : 0 < ξ) :
    HasDerivAt (fun x : ℝ => Complex.exp (-(Complex.I * n * x)) *
        (Complex.I * n * (Real.cosh (ξ * (π - x)) : ℂ) - ξ * (Real.sinh (ξ * (π - x)) : ℂ)) /
          ((n : ℂ) ^ 2 + (ξ : ℂ) ^ 2))
      (Complex.exp (-(Complex.I * n * x)) * (Real.cosh (ξ * (π - x)) : ℂ)) x := by
  have h0 : HasDerivAt (fun x : ℝ => -(Complex.I * n * (x : ℂ))) (-(Complex.I * n * 1)) x :=
    ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (Complex.I * n)).neg
  have h1 := h0.cexp
  have hin : HasDerivAt (fun x : ℝ => ξ * (π - x)) (ξ * -1) x :=
    ((hasDerivAt_id x).const_sub π).const_mul ξ
  have hc : HasDerivAt (fun x : ℝ => (Real.cosh (ξ * (π - x)) : ℂ))
      ((Real.sinh (ξ * (π - x)) * (ξ * -1) : ℝ) : ℂ) x :=
    ((Real.hasDerivAt_cosh _).comp x hin).ofReal_comp
  have hs : HasDerivAt (fun x : ℝ => (Real.sinh (ξ * (π - x)) : ℂ))
      ((Real.cosh (ξ * (π - x)) * (ξ * -1) : ℝ) : ℂ) x :=
    ((Real.hasDerivAt_sinh _).comp x hin).ofReal_comp
  have hcomb : HasDerivAt
      (fun x : ℝ => Complex.I * n * (Real.cosh (ξ * (π - x)) : ℂ) -
        ξ * (Real.sinh (ξ * (π - x)) : ℂ))
      (Complex.I * n * ((Real.sinh (ξ * (π - x)) * (ξ * -1) : ℝ) : ℂ) -
        ξ * ((Real.cosh (ξ * (π - x)) * (ξ * -1) : ℝ) : ℂ)) x :=
    (hc.const_mul _).sub (hs.const_mul _)
  have hD : ((n : ℂ) ^ 2 + (ξ : ℂ) ^ 2) ≠ 0 := by
    have : (0:ℝ) < (n:ℝ)^2 + ξ^2 := by positivity
    exact_mod_cast this.ne'
  convert (h1.mul hcomb).div_const ((n : ℂ) ^ 2 + (ξ : ℂ) ^ 2) using 1
  field_simp
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The Fourier coefficients of the `2π`-periodic function equal to `cosh (ξ (π - x))` on
`[0, 2π)` are `ξ sinh (π ξ) / (π (n² + ξ²))`. -/
private theorem coeff_cosh (ξ : ℝ) (hξ : 0 < ξ) (n : ℤ) :
    AddCircle.fourierCoeff (AddCircle.liftIco (2 * π) 0 (fun x : ℝ => (Real.cosh (ξ * (π - x)) : ℂ))) n =
      ((ξ * Real.sinh (π * ξ) / (π * ((n : ℝ) ^ 2 + ξ ^ 2)) : ℝ) : ℂ) := by
  rw [fourierCoeff_liftIco_eq, fourierCoeffOn_eq_integral]
  have hint : ∫ x in (0:ℝ)..(0 + 2 * π), (AddCircle.fourier (-n)) (x : AddCircle (0 + 2 * π - 0)) •
      (Real.cosh (ξ * (π - x)) : ℂ) =
      ∫ x in (0:ℝ)..(0 + 2 * π),
        Complex.exp (-(Complex.I * n * x)) * (Real.cosh (ξ * (π - x)) : ℂ) := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    simp only [fourier_coe_apply, smul_eq_mul]
    congr 2
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
    ring
  rw [hint, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_antideriv ξ n x hξ) (by
      apply Continuous.intervalIntegrable
      fun_prop)]
  have he : Complex.exp (-(Complex.I * n * ((0 + 2 * π : ℝ) : ℂ))) = 1 := by
    rw [← Complex.exp_int_mul_two_pi_mul_I (-n)]
    congr 1
    push_cast
    ring
  have hc : Real.cosh (ξ * (π - (0 + 2 * π))) = Real.cosh (π * ξ) := by
    rw [← Real.cosh_neg]; ring_nf
  have hs : Real.sinh (ξ * (π - (0 + 2 * π))) = -Real.sinh (π * ξ) := by
    rw [← Real.sinh_neg]; ring_nf
  have hD : ((n : ℂ) ^ 2 + (ξ : ℂ) ^ 2) ≠ 0 := by
    have : (0:ℝ) < (n:ℝ)^2 + ξ^2 := by positivity
    exact_mod_cast this.ne'
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [he, hc, hs]
  simp only [sub_zero, zero_add, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero,
    one_mul]
  rw [mul_comm ξ π, Complex.real_smul]
  push_cast
  field_simp
  ring

/-- The two-sided series `∑_{n ∈ ℤ} 1 / (n² + ξ²)` converges. -/
private theorem summable_inv_sq_add (ξ : ℝ) (hξ : 0 < ξ) :
    Summable (fun n : ℤ => 1 / ((n : ℝ) ^ 2 + ξ ^ 2)) := by
  have hN : Summable (fun n : ℕ => 1 / ((n : ℝ) ^ 2 + ξ ^ 2)) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two))
    push_cast
    gcongr
    nlinarith
  refine Summable.of_nat_of_neg ?_ ?_
  · simpa using hN
  · simpa using hN

/-- Pointwise Fourier expansion of `cosh (ξ (π - t))` on `[0, 2π]`. -/
private theorem hasSum_fourier_cosh (ξ : ℝ) (hξ : 0 < ξ) (t : ℝ) (ht : t ∈ Set.Icc 0 (2 * π)) :
    HasSum (fun n : ℤ => ((ξ * Real.sinh (π * ξ) / (π * ((n : ℝ) ^ 2 + ξ ^ 2)) : ℝ) : ℂ) *
      Complex.exp (Complex.I * n * t)) (Real.cosh (ξ * (π - t)) : ℂ) := by
  set f : ℝ → ℂ := fun x => (Real.cosh (ξ * (π - x)) : ℂ) with hf
  have hper : f 0 = f (0 + 2 * π) := by
    simp only [hf, zero_add, sub_zero]
    rw [← Real.cosh_neg]; ring_nf
  let F : C(AddCircle (2 * π), ℂ) :=
    ⟨AddCircle.liftIco (2 * π) 0 f, AddCircle.liftIco_continuous hper (by fun_prop)⟩
  have hcoeff : (AddCircle.fourierCoeff F) = fun n : ℤ =>
      ((ξ * Real.sinh (π * ξ) / (π * ((n : ℝ) ^ 2 + ξ ^ 2)) : ℝ) : ℂ) := by
    funext n; exact coeff_cosh ξ hξ n
  have hsum : Summable (AddCircle.fourierCoeff F) := by
    rw [hcoeff, Complex.summable_ofReal]
    have := (summable_inv_sq_add ξ hξ).mul_left (ξ * Real.sinh (π * ξ) / π)
    refine this.congr (fun n => ?_)
    field_simp
  have h := has_pointwise_sum_fourier_series_of_summable hsum (t : AddCircle (2 * π))
  have hFt : F t = f t := by
    rcases eq_or_lt_of_le ht.2 with h2 | h2
    · have h0 : ((2 * π : ℝ) : AddCircle (2 * π)) = ((0 : ℝ) : AddCircle (2 * π)) := by
        rw [AddCircle.coe_period, QuotientAddGroup.mk_zero]
      change AddCircle.liftIco (2 * π) 0 f t = f t
      rw [h2, h0, AddCircle.liftIco_coe_apply (by simp [Real.pi_pos]), hper, zero_add]
    · change AddCircle.liftIco (2 * π) 0 f t = f t
      exact AddCircle.liftIco_coe_apply ⟨ht.1, by simpa using h2⟩
  rw [hFt] at h
  convert h using 1
  funext n
  rw [hcoeff, fourier_coe_apply, smul_eq_mul]
  congr 2
  have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

/-- Closed form of the cosine series: for `0 ≤ x ≤ 2π`,
`∑_{n ≥ 1} cos (n x) / (n² + ξ²) = π cosh (ξ (π - x)) / (2 ξ sinh (π ξ)) - 1 / (2 ξ²)`. -/
private theorem hasSum_cos_div (ξ : ℝ) (hξ : 0 < ξ) (x : ℝ) (hx : x ∈ Set.Icc 0 (2 * π)) :
    HasSum (fun n : ℕ => Real.cos ((n + 1 : ℝ) * x) / ((n + 1 : ℝ) ^ 2 + ξ ^ 2))
      (π / (2 * ξ) * Real.cosh (ξ * (π - x)) / Real.sinh (π * ξ) - 1 / (2 * ξ ^ 2)) := by
  set c : ℕ → ℝ := fun n => ξ * Real.sinh (π * ξ) / (π * ((n : ℝ) ^ 2 + ξ ^ 2)) with hc
  have h := (hasSum_fourier_cosh ξ hξ x hx).nat_add_neg
  have h2 : HasSum (fun n : ℕ => 2 * c n * Real.cos (n * x))
      (Real.cosh (ξ * (π - x)) + c 0) := by
    rw [← Complex.hasSum_ofReal]
    convert h using 1
    · funext n
      simp only [hc, Int.cast_natCast, Int.cast_neg, neg_sq]
      push_cast
      rw [Complex.cos]
      ring_nf
    · simp [hc]
  have h3 := (hasSum_nat_add_iff' 1).mpr h2
  have hs : 0 < Real.sinh (π * ξ) := Real.sinh_pos_iff.mpr (by positivity)
  have h4 := h3.mul_left (π / (2 * ξ * Real.sinh (π * ξ)))
  convert h4 using 1
  · funext n
    simp only [hc]
    push_cast
    field_simp
  · simp only [hc, Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero, Real.cos_zero,
      zero_mul, mul_one]
    field_simp
    ring

/-- The cosine series `∑_{n ≥ 1} cos (n x) / (n² + ξ²)` appearing in `circle_form_ge`. -/
private noncomputable def cosSeries (ξ x : ℝ) : ℝ :=
  ∑' n : ℕ, Real.cos ((n + 1 : ℝ) * x) / ((n + 1 : ℝ) ^ 2 + ξ ^ 2)

/-- `cos ((n + 1) |x|) = cos ((n + 1) x)`. -/
private theorem cos_succ_mul_abs (n : ℕ) (x : ℝ) :
    Real.cos ((n + 1 : ℝ) * |x|) = Real.cos ((n + 1 : ℝ) * x) := by
  rw [← Real.cos_abs ((n + 1 : ℝ) * x), abs_mul, abs_of_pos (by positivity : (0:ℝ) < n + 1)]

/-- Closed form of the cosine series for `|x| ≤ 2π`. -/
private theorem hasSum_cosSeries {ξ : ℝ} (hξ : 0 < ξ) {x : ℝ} (hx : |x| ≤ 2 * π) :
    HasSum (fun n : ℕ => Real.cos ((n + 1 : ℝ) * x) / ((n + 1 : ℝ) ^ 2 + ξ ^ 2))
      (π / (2 * ξ) * Real.cosh (ξ * (π - |x|)) / Real.sinh (π * ξ) - 1 / (2 * ξ ^ 2)) := by
  have := hasSum_cos_div ξ hξ |x| ⟨abs_nonneg x, hx⟩
  simpa only [cos_succ_mul_abs] using this

/-- `cosSeries ξ x + 1 / (2 ξ²) = π cosh (ξ (π - |x|)) / (2 ξ sinh (π ξ))` for `|x| ≤ 2π`. -/
private theorem cosSeries_eq {ξ : ℝ} (hξ : 0 < ξ) {x : ℝ} (hx : |x| ≤ 2 * π) :
    cosSeries ξ x + 1 / (2 * ξ ^ 2) =
      π / (2 * ξ * Real.sinh (π * ξ)) * Real.cosh (ξ * (π - |x|)) := by
  rw [cosSeries, (hasSum_cosSeries hξ hx).tsum_eq]
  ring

/-- `cosSeries ξ` is `2π`-periodic. -/
private theorem cosSeries_sub_zsmul (ξ x : ℝ) (z : ℤ) :
    cosSeries ξ (x + z • (2 * π)) = cosSeries ξ x := by
  unfold cosSeries
  refine tsum_congr (fun n => ?_)
  rw [zsmul_eq_mul, mul_add, show (n + 1 : ℝ) * (z * (2 * π)) = ((n + 1 : ℕ) * z : ℤ) * (2 * π) by
    push_cast; ring]
  rw [Real.cos_add_int_mul_two_pi]

/-- The matrix `cosSeries ξ (x_k - x_l)` is positive semidefinite. -/
private theorem cosSeries_psd {m : ℕ} {ξ : ℝ} (hξ : 0 < ξ) (x : Fin m → ℝ)
    (hx : ∀ k l, |x k - x l| ≤ 2 * π) (w : Fin m → ℝ) :
    0 ≤ ∑ k, ∑ l, w k * w l * cosSeries ξ (x k - x l) := by
  have hs : HasSum (fun n : ℕ => ∑ k, ∑ l, w k * w l *
      (Real.cos ((n + 1 : ℝ) * (x k - x l)) / ((n + 1 : ℝ) ^ 2 + ξ ^ 2)))
      (∑ k, ∑ l, w k * w l * cosSeries ξ (x k - x l)) := by
    refine hasSum_sum (fun k _ => hasSum_sum (fun l _ => ?_))
    exact (hasSum_cosSeries hξ (hx k l)).summable.hasSum.mul_left (w k * w l)
  refine hs.nonneg (fun n => ?_)
  set a : ℝ := (n + 1 : ℝ)
  have e : ∑ k, ∑ l, w k * w l * (Real.cos (a * (x k - x l)) / (a ^ 2 + ξ ^ 2)) =
      ((∑ k, w k * Real.cos (a * x k)) * (∑ k, w k * Real.cos (a * x k)) +
        (∑ k, w k * Real.sin (a * x k)) * (∑ k, w k * Real.sin (a * x k))) /
        (a ^ 2 + ξ ^ 2) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [mul_sub, Real.cos_sub]
    ring
  rw [e]
  exact div_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (by positivity)

end MathlibExt.NumberTheory.SchinzelZassenhaus.CirclePSD

/-! ### Discrete core of Dubinin's inequality for the hyperbolic kernel

For angles `0 ≤ q_0 < ⋯ < q_{m-1} < 2π` with gaps `L_j` (cyclically, summing to `2π`) and
`ξ > 0`, the vector `v_l = tanh (ξ L_l / 2) + tanh (ξ L_{l-1} / 2)` satisfies
`∑_l v_l cosh (ξ (π - |q_k - q_l|)) = 2 sinh (π ξ)` for every `k` (a telescoping sum).
With Cauchy–Schwarz for a positive semidefinite form and Jensen's inequality for the concave
function `tanh`, this gives
`∑_{k,l} c_k c_l cosh (ξ (π - |q_k - q_l|)) ≥ sinh (π ξ) / (m tanh (π ξ / m)) · (∑ c_k)²`.
-/

namespace MathlibExt.NumberTheory.SchinzelZassenhaus.CirclePSD

open Real

/-- `sinh d ≤ d cosh d` for `d ≥ 0`, i.e. `tanh d ≤ d`. -/
private theorem sinh_le_mul_cosh {d : ℝ} (hd : 0 ≤ d) : Real.sinh d ≤ d * Real.cosh d := by
  have hder : ∀ x : ℝ, HasDerivAt (fun x => x * Real.cosh x - Real.sinh x) (x * Real.sinh x) x := by
    intro x
    convert ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x) using 1
    · rfl
    · simp only [id]; ring
  have hmono : MonotoneOn (fun x => x * Real.cosh x - Real.sinh x) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Continuous.continuousOn (by fun_prop))
    · exact fun x _ => (hder x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hder x).deriv]
      exact mul_nonneg hx.out.le (Real.sinh_nonneg_iff.mpr hx.out.le)
  have := hmono (Set.mem_Ici.mpr le_rfl) hd hd
  simp at this
  linarith

/-- Tangent-line bound expressing the concavity of `tanh` on `[0, ∞)`. -/
private theorem tanh_le_tangent {u b : ℝ} (hu : 0 ≤ u) (hb : 0 ≤ b) :
    Real.tanh u ≤ Real.tanh b + (u - b) / Real.cosh b ^ 2 := by
  have hcu := Real.cosh_pos u
  have hcb := Real.cosh_pos b
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
  have key : Real.sinh (u - b) * Real.cosh b ≤ (u - b) * Real.cosh u := by
    rcases le_total b u with h | h
    · -- u = b + d, d ≥ 0
      have hd : 0 ≤ u - b := by linarith
      have h1 := sinh_le_mul_cosh hd
      have h2 : Real.cosh b * Real.cosh (u - b) ≤ Real.cosh u := by
        have : Real.cosh u = Real.cosh (b + (u - b)) := by ring_nf
        rw [this, Real.cosh_add]
        have := mul_nonneg (Real.sinh_nonneg_iff.mpr hb) (Real.sinh_nonneg_iff.mpr hd)
        linarith
      calc Real.sinh (u - b) * Real.cosh b ≤ (u - b) * Real.cosh (u - b) * Real.cosh b :=
            mul_le_mul_of_nonneg_right h1 hcb.le
        _ = (u - b) * (Real.cosh b * Real.cosh (u - b)) := by ring
        _ ≤ (u - b) * Real.cosh u := mul_le_mul_of_nonneg_left h2 hd
    · -- u = b - e, e ≥ 0
      have he : 0 ≤ b - u := by linarith
      have h1 : b - u ≤ Real.sinh (b - u) * Real.cosh (b - u) := by
        have := Real.self_le_sinh_iff.mpr (by linarith : 0 ≤ 2 * (b - u))
        rw [Real.sinh_two_mul] at this
        linarith
      have h2 : Real.cosh u * Real.cosh (b - u) ≤ Real.cosh b := by
        have : Real.cosh b = Real.cosh (u + (b - u)) := by ring_nf
        rw [this, Real.cosh_add]
        have := mul_nonneg (Real.sinh_nonneg_iff.mpr hu) (Real.sinh_nonneg_iff.mpr he)
        linarith
      have hs : Real.sinh (u - b) = -Real.sinh (b - u) := by
        rw [← Real.sinh_neg]; ring_nf
      rw [hs]
      have hsn : 0 ≤ Real.sinh (b - u) := Real.sinh_nonneg_iff.mpr he
      nlinarith [mul_le_mul_of_nonneg_left h2 hsn, mul_le_mul_of_nonneg_right h1 hcu.le]
  have hsub : Real.sinh u / Real.cosh u - Real.sinh b / Real.cosh b =
      Real.sinh (u - b) / (Real.cosh u * Real.cosh b) := by
    rw [Real.sinh_sub]; field_simp
  have : Real.sinh (u - b) / (Real.cosh u * Real.cosh b) ≤ (u - b) / Real.cosh b ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc Real.sinh (u - b) * Real.cosh b ^ 2
        = (Real.sinh (u - b) * Real.cosh b) * Real.cosh b := by ring
      _ ≤ ((u - b) * Real.cosh u) * Real.cosh b := mul_le_mul_of_nonneg_right key hcb.le
      _ = (u - b) * (Real.cosh u * Real.cosh b) := by ring
  linarith

/-- `tanh h (cosh a + cosh (a - 2h)) = sinh a - sinh (a - 2h)`. -/
private theorem tanh_mul_cosh_add_cosh (a h : ℝ) :
    Real.tanh h * (Real.cosh a + Real.cosh (a - 2 * h)) = Real.sinh a - Real.sinh (a - 2 * h) := by
  obtain ⟨y, rfl⟩ : ∃ y, a = y + h := ⟨a - h, by ring⟩
  rw [show y + h - 2 * h = y - h by ring]
  rw [Real.cosh_add, Real.cosh_sub, Real.sinh_add, Real.sinh_sub, Real.tanh_eq_sinh_div_cosh]
  have := Real.cosh_pos h
  field_simp
  ring

/-- A window of length `m` of an `m`-periodic sequence has the same sum as `[0, m)`. -/
private theorem sum_range_periodic_shift {m : ℕ} (H : ℕ → ℝ) (hH : ∀ j, H (j + m) = H j) (k : ℕ) :
    ∑ i ∈ Finset.range m, H (k + i) = ∑ i ∈ Finset.range m, H i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← ih]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun i => H (k + i))]
    have : H (k + 1 + m') = H (k + 0) := by
      rw [show k + 1 + m' = k + (m' + 1) by ring, hH, add_zero]
    rw [this]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    congr 1; ring

/-- Cauchy–Schwarz inequality for a symmetric positive semidefinite bilinear form. -/
private theorem sq_le_of_psd {ι : Type*} [Fintype ι] (M : ι → ι → ℝ) (hsym : ∀ k l, M k l = M l k)
    (hpsd : ∀ w : ι → ℝ, 0 ≤ ∑ k, ∑ l, w k * w l * M k l) (c v : ι → ℝ) :
    (∑ k, ∑ l, c k * v l * M k l) ^ 2 ≤
      (∑ k, ∑ l, c k * c l * M k l) * (∑ k, ∑ l, v k * v l * M k l) := by
  set A := ∑ k, ∑ l, v k * v l * M k l
  set B := ∑ k, ∑ l, c k * v l * M k l
  set C := ∑ k, ∑ l, c k * c l * M k l
  have hB' : ∑ k, ∑ l, v k * c l * M k l = B := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
    rw [hsym]; ring
  have hq : ∀ x : ℝ, 0 ≤ A * (x * x) + (2 * B) * x + C := by
    intro x
    have := hpsd (fun k => c k + x * v k)
    have e : ∑ k, ∑ l, (c k + x * v k) * (c l + x * v l) * M k l =
        C + x * B + x * (∑ k, ∑ l, v k * c l * M k l) + x * x * A := by
      simp only [A, B, C, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
      ring
    rw [e, hB'] at this
    linarith
  have := discrim_le_zero hq
  unfold discrim at this
  nlinarith

/-- The extension `j ↦ q (j mod m) + 2π ⌊j / m⌋` of a finite sequence of angles. -/
private noncomputable def extP {m : ℕ} (hm : 0 < m) (q : Fin m → ℝ) (j : ℕ) : ℝ :=
  q ⟨j % m, Nat.mod_lt _ hm⟩ + 2 * π * (j / m : ℕ)

/-- Value of `extP` at `m a + r` with `r < m`. -/
private theorem extP_mul_add {m : ℕ} (hm : 0 < m) (q : Fin m → ℝ) (a r : ℕ) (hr : r < m) :
    extP hm q (m * a + r) = q ⟨r, hr⟩ + 2 * π * a := by
  unfold extP
  have h1 : (m * a + r) % m = r := by
    rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hr
  have h2 : (m * a + r) / m = a := by
    rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hr, add_zero]
  simp only [h1, h2]

/-- `extP` agrees with `q` on `[0, m)`. -/
private theorem extP_of_lt {m : ℕ} (hm : 0 < m) (q : Fin m → ℝ) (j : ℕ) (hj : j < m) :
    extP hm q j = q ⟨j, hj⟩ := by
  have := extP_mul_add hm q 0 j hj
  simpa using this

/-- `extP` is `2π`-quasi-periodic with period `m`. -/
private theorem extP_add {m : ℕ} (hm : 0 < m) (q : Fin m → ℝ) (j : ℕ) :
    extP hm q (j + m) = extP hm q j + 2 * π := by
  have hj := Nat.div_add_mod j m
  have hr := Nat.mod_lt j hm
  conv_lhs => rw [← hj, show m * (j / m) + j % m + m = m * (j / m + 1) + j % m by ring]
  conv_rhs => rw [← hj]
  rw [extP_mul_add hm q _ _ hr, extP_mul_add hm q _ _ hr]
  push_cast; ring

/-- The extension of a strictly increasing sequence in `[0, 2π)` is strictly increasing. -/
private theorem extP_strictMono {m : ℕ} (hm : 0 < m) (q : Fin m → ℝ) (hq : StrictMono q)
    (h0 : ∀ i, 0 ≤ q i) (h2 : ∀ i, q i < 2 * π) : StrictMono (extP hm q) := by
  refine strictMono_nat_of_lt_succ (fun j => ?_)
  have hj := Nat.div_add_mod j m
  have hr := Nat.mod_lt j hm
  rcases Nat.lt_or_ge (j % m + 1) m with h | h
  · rw [← hj, show m * (j / m) + j % m + 1 = m * (j / m) + (j % m + 1) by ring,
      extP_mul_add hm q _ _ hr, extP_mul_add hm q _ _ h]
    have : q ⟨j % m, hr⟩ < q ⟨j % m + 1, h⟩ := hq (Fin.mk_lt_mk.mpr (by omega))
    linarith
  · have he : j % m + 1 = m := by omega
    rw [← hj, show m * (j / m) + j % m + 1 = m * (j / m + 1) + 0 by rw [add_assoc, he]; ring,
      extP_mul_add hm q _ _ hr, extP_mul_add hm q _ _ hm]
    have := h0 ⟨0, hm⟩
    have := h2 ⟨j % m, hr⟩
    push_cast
    nlinarith [Real.pi_pos]

/-- The telescoping identity behind `G v = 1`: with `t_j = tanh (ξ L_j / 2)` for the gaps
`L_j = P (j + 1) - P j`, summing `(t_j + t_{j-1}) cosh (ξ (π - (P j - P k)))` over one period
starting at `k` gives `2 sinh (π ξ)`. -/
private theorem sum_tanh_add_mul_cosh_eq {m : ℕ} (hm : 0 < m) (P : ℕ → ℝ)
    (hP : ∀ j, P (j + m) = P j + 2 * π)
    (ξ : ℝ) (t : ℕ → ℝ) (ht_def : ∀ j, t j = Real.tanh (ξ * (P (j + 1) - P j) / 2)) (k : ℕ) :
    ∑ i ∈ Finset.range m, (t (k + i) + t (k + i + m - 1)) *
        Real.cosh (ξ * (π - (P (k + i) - P k))) = 2 * Real.sinh (π * ξ) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have ht : ∀ j, t (j + (m' + 1)) = t j := by
    intro j
    rw [ht_def, ht_def, show j + (m' + 1) + 1 = (j + 1) + (m' + 1) by ring, hP, hP]
    ring_nf
  have hidx : ∀ i, k + i + (m' + 1) - 1 = k + i + m' := fun i => by omega
  simp only [hidx]
  have hgk : Real.cosh (ξ * (π - (P (k + 0) - P k))) =
      Real.cosh (ξ * (π - (P (k + m' + 1) - P k))) := by
    rw [show k + m' + 1 = k + (m' + 1) by ring, hP, add_zero, ← Real.cosh_neg]
    ring_nf
  have hsecond :
      ∑ i ∈ Finset.range (m' + 1), t (k + i + m') * Real.cosh (ξ * (π - (P (k + i) - P k))) =
      ∑ i ∈ Finset.range (m' + 1), t (k + i) * Real.cosh (ξ * (π - (P (k + i + 1) - P k))) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have h1 : ∑ i ∈ Finset.range m', t (k + (i + 1) + m') *
        Real.cosh (ξ * (π - (P (k + (i + 1)) - P k))) =
        ∑ i ∈ Finset.range m', t (k + i) * Real.cosh (ξ * (π - (P (k + i + 1) - P k))) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [show k + (i + 1) + m' = k + i + (m' + 1) by ring, ht,
        show k + (i + 1) = k + i + 1 by ring]
    rw [h1, hgk, add_zero]
  have hterm : ∀ i, t (k + i) * (Real.cosh (ξ * (π - (P (k + i) - P k))) +
      Real.cosh (ξ * (π - (P (k + i + 1) - P k)))) =
      Real.sinh (ξ * (π - (P (k + i) - P k))) - Real.sinh (ξ * (π - (P (k + i + 1) - P k))) := by
    intro i
    have := tanh_mul_cosh_add_cosh (ξ * (π - (P (k + i) - P k)))
      (ξ * (P (k + i + 1) - P (k + i)) / 2)
    rw [show ξ * (π - (P (k + i) - P k)) - 2 * (ξ * (P (k + i + 1) - P (k + i)) / 2) =
      ξ * (π - (P (k + i + 1) - P k)) by ring] at this
    rw [ht_def]
    exact this
  calc ∑ i ∈ Finset.range (m' + 1), (t (k + i) + t (k + i + m')) *
          Real.cosh (ξ * (π - (P (k + i) - P k)))
      = ∑ i ∈ Finset.range (m' + 1), t (k + i) * Real.cosh (ξ * (π - (P (k + i) - P k))) +
          ∑ i ∈ Finset.range (m' + 1),
            t (k + i + m') * Real.cosh (ξ * (π - (P (k + i) - P k))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_); ring
    _ = ∑ i ∈ Finset.range (m' + 1), (Real.sinh (ξ * (π - (P (k + i) - P k))) -
          Real.sinh (ξ * (π - (P (k + (i + 1)) - P k)))) := by
        rw [hsecond, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← add_assoc, ← mul_add, hterm]
    _ = 2 * Real.sinh (π * ξ) := by
        rw [Finset.sum_range_sub' (fun i => Real.sinh (ξ * (π - (P (k + i) - P k))))]
        simp only [add_zero, sub_self, sub_zero]
        rw [hP, show ξ * (π - (P k + 2 * π - P k)) = -(π * ξ) by ring, Real.sinh_neg, mul_comm ξ π]
        ring

/-- Jensen's inequality for the concave function `tanh`: if nonnegative gaps `L_j` sum to `2π`,
then `∑_{j < m} tanh (ξ L_j / 2) ≤ m tanh (π ξ / m)`. -/
private theorem sum_tanh_le {m : ℕ} (hm : 0 < m) (Lg : ℕ → ℝ) (hL : ∀ j, 0 ≤ Lg j)
    (hsum : ∑ j ∈ Finset.range m, Lg j = 2 * π) {ξ : ℝ} (hξ : 0 < ξ) :
    ∑ j ∈ Finset.range m, Real.tanh (ξ * Lg j / 2) ≤ m * Real.tanh (π * ξ / m) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hb : 0 ≤ π * ξ / m := by positivity
  calc ∑ j ∈ Finset.range m, Real.tanh (ξ * Lg j / 2)
      ≤ ∑ j ∈ Finset.range m,
          (Real.tanh (π * ξ / m) + (ξ * Lg j / 2 - π * ξ / m) / Real.cosh (π * ξ / m) ^ 2) :=
        Finset.sum_le_sum (fun j _ => tanh_le_tangent (by have := hL j; positivity) hb)
    _ = m * Real.tanh (π * ξ / m) := by
        have h1 : ∑ j ∈ Finset.range m, ξ * Lg j / 2 = ξ * π := by
          rw [← Finset.sum_div, ← Finset.mul_sum, hsum]; ring
        rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib, h1]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
        ring

/-- For `|x| < 2π`, the kernel `cosh (ξ (π - |x|))` agrees with its `2π`-periodic version. -/
private theorem cosh_abs_eq_toIcoMod (ξ x : ℝ) (hx1 : -(2 * π) < x) (hx2 : x < 2 * π) :
    Real.cosh (ξ * (π - |x|)) = Real.cosh (ξ * (π - toIcoMod Real.two_pi_pos 0 x)) := by
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h, (toIcoMod_eq_self Real.two_pi_pos).mpr ⟨h, by linarith⟩]
  · rw [abs_of_neg h, ← toIcoMod_add_right,
      (toIcoMod_eq_self Real.two_pi_pos).mpr ⟨by linarith, by linarith⟩, ← Real.cosh_neg]
    ring_nf

/-- For sorted angles `q`, the vector `v_l = t_l + t_{l-1}` (with `t` the `tanh` of half the
gaps) satisfies `∑_l v_l cosh (ξ (π - |q_k - q_l|)) = 2 sinh (π ξ)` for every `k`. -/
private theorem sum_tanh_add_mul_cosh_abs_eq {m : ℕ} (hm : 0 < m) (q : Fin m → ℝ)
    (hq : StrictMono q)
    (h0 : ∀ i, 0 ≤ q i) (h2 : ∀ i, q i < 2 * π) (ξ : ℝ) (k : Fin m) :
    ∑ l : Fin m, (Real.tanh (ξ * (extP hm q (l + 1) - extP hm q l) / 2) +
        Real.tanh (ξ * (extP hm q (l + m - 1 + 1) - extP hm q (l + m - 1)) / 2)) *
        Real.cosh (ξ * (π - |q k - q l|)) = 2 * Real.sinh (π * ξ) := by
  set P := extP hm q with hPdef
  have hP : ∀ j, P (j + m) = P j + 2 * π := extP_add hm q
  have hPm : StrictMono P := extP_strictMono hm q hq h0 h2
  set t : ℕ → ℝ := fun j => Real.tanh (ξ * (P (j + 1) - P j) / 2) with ht_def
  have ht : ∀ j, t (j + m) = t j := by
    intro j
    simp only [ht_def]
    rw [show j + m + 1 = (j + 1) + m by ring, hP, hP]
    ring_nf
  have hPlt : ∀ j : Fin m, P j = q j := fun j => extP_of_lt hm q j j.2
  set γ : ℝ → ℝ := fun x => Real.cosh (ξ * (π - toIcoMod Real.two_pi_pos 0 x)) with hγ
  set H : ℕ → ℝ := fun j => (t j + t (j + m - 1)) * γ (P j - P k) with hH
  have hHper : ∀ j, H (j + m) = H j := by
    intro j
    simp only [hH, hγ]
    rw [show j + m + m - 1 = (j + m - 1) + m by omega, ht, ht, hP,
      show P j + 2 * π - P k = (P j - P k) + 2 * π by ring, toIcoMod_add_right]
  have hrow : ∀ l : Fin m, (t l + t (l + m - 1)) * Real.cosh (ξ * (π - |q k - q l|)) = H l := by
    intro l
    simp only [hH, hγ]
    rw [hPlt, hPlt, abs_sub_comm,
      cosh_abs_eq_toIcoMod ξ _ (by linarith [h0 l, h2 k]) (by linarith [h0 k, h2 l])]
  change ∑ l : Fin m, (t l + t (l + m - 1)) * Real.cosh (ξ * (π - |q k - q l|)) = _
  simp only [hrow]
  rw [Fin.sum_univ_eq_sum_range H m, ← sum_range_periodic_shift H hHper k]
  rw [← sum_tanh_add_mul_cosh_eq hm P hP ξ t (fun j => rfl) k]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  simp only [hH, hγ]
  have hi' : i < m := Finset.mem_range.mp hi
  have hlo : P k ≤ P (k + i) := hPm.monotone (by omega)
  have hhi : P (k + i) < P (k + m) := hPm (by omega)
  rw [hP] at hhi
  rw [(toIcoMod_eq_self Real.two_pi_pos).mpr ⟨by linarith, by linarith⟩]

/-- The discrete Dubinin inequality for sorted angles, for the kernel
`cosh (ξ (π - |q_k - q_l|))`, assuming it is positive semidefinite. -/
private theorem sorted_bound {m : ℕ} (hm : 0 < m) (q : Fin m → ℝ) (hq : StrictMono q)
    (h0 : ∀ i, 0 ≤ q i) (h2 : ∀ i, q i < 2 * π) {ξ : ℝ} (hξ : 0 < ξ)
    (hpsd : ∀ w : Fin m → ℝ, 0 ≤ ∑ k, ∑ l, w k * w l * Real.cosh (ξ * (π - |q k - q l|)))
    (c : Fin m → ℝ) :
    Real.sinh (π * ξ) / (m * Real.tanh (π * ξ / m)) * (∑ k, c k) ^ 2 ≤
      ∑ k, ∑ l, c k * c l * Real.cosh (ξ * (π - |q k - q l|)) := by
  set M : Fin m → Fin m → ℝ := fun k l => Real.cosh (ξ * (π - |q k - q l|)) with hM
  have hsym : ∀ k l, M k l = M l k := fun k l => by simp only [hM, abs_sub_comm]
  set P := extP hm q with hPdef
  have hP : ∀ j, P (j + m) = P j + 2 * π := extP_add hm q
  have hPm : StrictMono P := extP_strictMono hm q hq h0 h2
  set t : ℕ → ℝ := fun j => Real.tanh (ξ * (P (j + 1) - P j) / 2) with ht_def
  have ht : ∀ j, t (j + m) = t j := by
    intro j
    simp only [ht_def]
    rw [show j + m + 1 = (j + 1) + m by ring, hP, hP]
    ring_nf
  have htpos : ∀ j, 0 < t j := by
    intro j
    simp only [ht_def]
    have : P j < P (j + 1) := hPm (Nat.lt_succ_self j)
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by nlinarith)) (Real.cosh_pos _)
  set v : Fin m → ℝ := fun l => t l + t (l + m - 1) with hv
  set s := Real.sinh (π * ξ) with hs
  have hspos : 0 < s := Real.sinh_pos_iff.mpr (by positivity)
  have hrow : ∀ k, ∑ l, v l * M k l = 2 * s := fun k =>
    sum_tanh_add_mul_cosh_abs_eq hm q hq h0 h2 ξ k
  set T := ∑ j ∈ Finset.range m, t j with hT
  have hTpos : 0 < T := Finset.sum_pos (fun j _ => htpos j) ⟨0, Finset.mem_range.mpr hm⟩
  have hsumv : ∑ l, v l = 2 * T := by
    simp only [hv, Finset.sum_add_distrib]
    rw [Fin.sum_univ_eq_sum_range (fun j => t j) m,
      Fin.sum_univ_eq_sum_range (fun j => t (j + m - 1)) m]
    have : ∑ i ∈ Finset.range m, t (i + m - 1) = ∑ i ∈ Finset.range m, t (m - 1 + i) :=
      Finset.sum_congr rfl (fun i _ => by rw [show i + m - 1 = m - 1 + i by omega])
    rw [this, sum_range_periodic_shift t ht]
    ring
  have hTle : T ≤ m * Real.tanh (π * ξ / m) := by
    have hL : ∑ j ∈ Finset.range m, (P (j + 1) - P j) = 2 * π := by
      rw [Finset.sum_range_sub P m]
      have := hP 0
      rw [zero_add] at this
      linarith
    exact sum_tanh_le hm (fun j => P (j + 1) - P j)
      (fun j => by have := hPm (Nat.lt_succ_self j); linarith) hL hξ
  have hB : ∑ k, ∑ l, c k * v l * M k l = 2 * s * ∑ k, c k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← hrow k, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun l _ => ?_); ring
  have hA : ∑ k, ∑ l, v k * v l * M k l = 2 * s * (2 * T) := by
    rw [← hsumv, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← hrow k, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun l _ => ?_); ring
  have hcs := sq_le_of_psd M hsym hpsd c v
  rw [hB, hA] at hcs
  set C := ∑ k, ∑ l, c k * c l * M k l
  have hmt : 0 < m * Real.tanh (π * ξ / m) := lt_of_lt_of_le hTpos hTle
  have h1 : s * (∑ k, c k) ^ 2 ≤ C * T := by nlinarith
  calc s / (m * Real.tanh (π * ξ / m)) * (∑ k, c k) ^ 2
      = s * (∑ k, c k) ^ 2 / (m * Real.tanh (π * ξ / m)) := by ring
    _ ≤ s * (∑ k, c k) ^ 2 / T :=
        div_le_div_of_nonneg_left (by positivity) hTpos hTle
    _ ≤ C := by rw [div_le_iff₀ hTpos]; exact h1

end MathlibExt.NumberTheory.SchinzelZassenhaus.CirclePSD

namespace MathlibExt.NumberTheory.SchinzelZassenhaus

namespace CirclePSD

open Real

/-- `∑_{l ≥ 1} 1 / ((l m)² + ξ²) = π cosh (π ξ / m) / (2 ξ m sinh (π ξ / m)) - 1 / (2 ξ²)`. -/
private theorem tsum_W {m : ℕ} (hm : 0 < m) {ξ : ℝ} (hξ : 0 < ξ) :
    ∑' l : ℕ, 1 / (((l + 1 : ℝ) * m) ^ 2 + ξ ^ 2) =
      π * Real.cosh (π * ξ / m) / (2 * ξ * m * Real.sinh (π * ξ / m)) - 1 / (2 * ξ ^ 2) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have h := (hasSum_cos_div (ξ / m) (by positivity) 0 ⟨le_rfl, by positivity⟩).mul_left
    (1 / (m : ℝ) ^ 2)
  refine (h.congr_fun ?_).tsum_eq.trans ?_
  · intro n
    simp only [mul_zero, Real.cos_zero]
    field_simp
  · rw [show π * (ξ / m) = π * ξ / m by ring, show ξ / m * (π - 0) = π * ξ / m by ring]
    have := Real.sinh_pos_iff.mpr (by positivity : 0 < π * ξ / m)
    field_simp

/-- For `m ≥ 1` angles pairwise incongruent modulo `2π`, `ξ > 0` and `a ∈ ℝ^m`,
`(∑_{l ≥ 1} 1 / ((l m)² + ξ²)) (∑ₖ aₖ)² ≤ ∑_{k,l} aₖ a_l cosSeries ξ (θₖ - θ_l)`. -/
private theorem real_form_ge (m : ℕ) (hm : 0 < m) (θ : Fin m → ℝ)
    (hθ : ∀ i j, i ≠ j → ∀ k : ℤ, θ i - θ j ≠ 2 * Real.pi * k) {ξ : ℝ} (hξ : 0 < ξ)
    (a : Fin m → ℝ) :
    (∑' l : ℕ, 1 / (((l + 1 : ℝ) * m) ^ 2 + ξ ^ 2)) * (∑ k, a k) ^ 2 ≤
      ∑ k, ∑ l, a k * a l * cosSeries ξ (θ k - θ l) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set r : Fin m → ℝ := fun k => toIcoMod Real.two_pi_pos 0 (θ k) with hr
  have hrmem : ∀ k, r k ∈ Set.Ico 0 (0 + 2 * π) := fun k => toIcoMod_mem_Ico _ _ _
  have hθr : ∀ k l, θ k - θ l = (r k - r l) +
      (toIcoDiv Real.two_pi_pos 0 (θ k) - toIcoDiv Real.two_pi_pos 0 (θ l)) • (2 * π) := by
    intro k l
    have hk := self_sub_toIcoMod Real.two_pi_pos 0 (θ k)
    have hl := self_sub_toIcoMod Real.two_pi_pos 0 (θ l)
    rw [sub_zsmul]
    simp only [hr]
    linarith
  have hS : ∀ k l, cosSeries ξ (θ k - θ l) = cosSeries ξ (r k - r l) := fun k l => by
    rw [hθr, cosSeries_sub_zsmul]
  have hinj : Function.Injective r := by
    intro i j hij
    by_contra hne
    apply hθ i j hne (toIcoDiv Real.two_pi_pos 0 (θ i) - toIcoDiv Real.two_pi_pos 0 (θ j))
    rw [hθr, hij, sub_self, zero_add, zsmul_eq_mul]
    ring
  set σ := Tuple.sort r
  set q : Fin m → ℝ := fun i => r (σ i) with hqdef
  have hq : StrictMono q :=
    (Tuple.monotone_sort r).strictMono_of_injective (hinj.comp σ.injective)
  have hq0 : ∀ i, 0 ≤ q i := fun i => (hrmem (σ i)).1
  have hq2 : ∀ i, q i < 2 * π := fun i => by simpa using (hrmem (σ i)).2
  have hqd : ∀ k l, |q k - q l| ≤ 2 * π := fun k l => by
    rw [abs_le]; constructor <;> linarith [hq0 k, hq0 l, hq2 k, hq2 l]
  set s := Real.sinh (π * ξ) with hs
  have hspos : 0 < s := Real.sinh_pos_iff.mpr (by positivity)
  have hconv : ∀ k l, Real.cosh (ξ * (π - |q k - q l|)) =
      (2 * ξ * s / π) * (cosSeries ξ (q k - q l) + 1 / (2 * ξ ^ 2)) := by
    intro k l
    rw [cosSeries_eq hξ (hqd k l)]
    field_simp
    rw [hs, mul_comm ξ π]
  have hsumc : ∀ w : Fin m → ℝ, ∑ k, ∑ l, w k * w l * Real.cosh (ξ * (π - |q k - q l|)) =
      (2 * ξ * s / π) * (∑ k, ∑ l, w k * w l * cosSeries ξ (q k - q l) +
        (∑ k, w k) ^ 2 / (2 * ξ ^ 2)) := by
    intro w
    simp only [hconv]
    rw [sq (∑ k, w k), Finset.sum_mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_div, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    ring
  have hpsd : ∀ w : Fin m → ℝ, 0 ≤ ∑ k, ∑ l, w k * w l * Real.cosh (ξ * (π - |q k - q l|)) := by
    intro w
    rw [hsumc]
    have := cosSeries_psd hξ q hqd w
    positivity
  have key := sorted_bound hm q hq hq0 hq2 hξ hpsd (fun i => a (σ i))
  rw [hsumc] at key
  have hsa : ∑ i, a (σ i) = ∑ k, a k := Equiv.sum_comp σ a
  have hSa : ∑ i, ∑ j, a (σ i) * a (σ j) * cosSeries ξ (q i - q j) =
      ∑ k, ∑ l, a k * a l * cosSeries ξ (θ k - θ l) := by
    simp only [hqdef, hS]
    rw [Equiv.sum_comp σ (fun k => ∑ j, a k * a (σ j) * cosSeries ξ (r k - r (σ j)))]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    exact Equiv.sum_comp σ (fun l => a k * a l * cosSeries ξ (r k - r l))
  rw [hsa, hSa] at key
  set X := ∑ k, a k
  set Y := ∑ k, ∑ l, a k * a l * cosSeries ξ (θ k - θ l)
  rw [tsum_W hm hξ]
  have hb := Real.sinh_pos_iff.mpr (by positivity : 0 < π * ξ / m)
  have hcb := Real.cosh_pos (π * ξ / m)
  rw [Real.tanh_eq_sinh_div_cosh] at key
  have e : (π * Real.cosh (π * ξ / m) / (2 * ξ * m * Real.sinh (π * ξ / m)) - 1 / (2 * ξ ^ 2)) *
      X ^ 2 = π / (2 * ξ * s) *
        (s / (m * (Real.sinh (π * ξ / m) / Real.cosh (π * ξ / m))) * X ^ 2) -
          X ^ 2 / (2 * ξ ^ 2) := by
    field_simp
  have e2 :
      π / (2 * ξ * s) * (2 * ξ * s / π * (Y + X ^ 2 / (2 * ξ ^ 2))) - X ^ 2 / (2 * ξ ^ 2) = Y := by
    field_simp
    ring
  rw [e, ← e2]
  have : 0 ≤ π / (2 * ξ * s) := by positivity
  linarith [mul_le_mul_of_nonneg_left key this]

end CirclePSD

open Real CirclePSD

/-- **Discrete core of Dubinin's inequality.** Let $m \ge 1$, let $\theta_0, \dots, \theta_{m-1}$ be
real numbers that are pairwise incongruent modulo $2\pi$, let $\xi > 0$ and $c \in \mathbb{C}^m$.
Then

$$\Bigl(\sum_{l \ge 1} \frac{1}{(lm)^2 + \xi^2}\Bigr) \Bigl\lVert \sum_k c_k \Bigr\rVert^2 \le
  \sum_{k, l} \operatorname{Re}(c_k \overline{c_l}) \sum_{n \ge 1}
  \frac{\cos(n(\theta_k - \theta_l))}{n^2 + \xi^2}.$$

Source: V. Dimitrov, *A proof of the Schinzel–Zassenhaus conjecture on polynomials*,
arXiv:1912.12545v1, Section 3, Theorem 3 (Dubinin's bound for the transfinite diameter of a
hedgehog); the source does not state this inequality. -/
theorem circle_form_ge (m : ℕ) (hm : 0 < m) (θ : Fin m → ℝ)
    (hθ : ∀ i j, i ≠ j → ∀ k : ℤ, θ i - θ j ≠ 2 * Real.pi * k) (ξ : ℝ) (hξ : 0 < ξ)
    (c : Fin m → ℂ) :
    (∑' l : ℕ, 1 / (((l + 1 : ℝ) * m) ^ 2 + ξ ^ 2)) * ‖∑ k, c k‖ ^ 2 ≤
      ∑ k, ∑ l, (c k * (starRingEnd ℂ) (c l)).re *
        ∑' n : ℕ, Real.cos ((n + 1 : ℝ) * (θ k - θ l)) / ((n + 1 : ℝ) ^ 2 + ξ ^ 2) := by
  have hre := real_form_ge m hm θ hθ hξ (fun k => (c k).re)
  have him := real_form_ge m hm θ hθ hξ (fun k => (c k).im)
  have hnorm : ‖∑ k, c k‖ ^ 2 = (∑ k, (c k).re) ^ 2 + (∑ k, (c k).im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
    ring
  have hrhs : ∑ k, ∑ l, (c k * (starRingEnd ℂ) (c l)).re * cosSeries ξ (θ k - θ l) =
      ∑ k, ∑ l, (c k).re * (c l).re * cosSeries ξ (θ k - θ l) +
        ∑ k, ∑ l, (c k).im * (c l).im * cosSeries ξ (θ k - θ l) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  change _ ≤ ∑ k, ∑ l, (c k * (starRingEnd ℂ) (c l)).re * cosSeries ξ (θ k - θ l)
  rw [hnorm, hrhs, mul_add]
  exact add_le_add hre him

end MathlibExt.NumberTheory.SchinzelZassenhaus
