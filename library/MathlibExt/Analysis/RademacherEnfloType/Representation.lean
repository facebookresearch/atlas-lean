/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.RademacherEnfloType.Cube
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Ivanisvili–van Handel–Volberg representation of $f(x) - f(-x)$

For $s \in [-1, 1]$ let $Q_s f(x) = \mathbb{E} f(x \xi)$, where $\xi_1, \dots, \xi_n$ are
independent signs with mean $s$. Then $Q_1 f(x) = f(x)$ and $Q_{-1} f(x) = f(-x)$, and with
$s = -\cos\theta$,
$$
\frac{d}{d\theta} Q_{-\cos\theta} f(x) =
\mathbb{E}\Bigl[\sum_j \delta_j D_j f(x\xi)\Bigr], \qquad
\delta_j = \frac{\xi_j - s}{\sqrt{1 - s^2}} ,
$$
for $0 < \theta < \pi$. Integrating over $[0, \pi]$ gives
$f(x) - f(-x) = \int_0^\pi \mathbb{E}\bigl[\sum_j \delta_j D_j f(x\xi)\bigr]\, d\theta$.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.RademacherEnfloTypeWanted

namespace RademacherEnfloType

open Function Finset MeasureTheory

/-- **Integrand of the Ivanisvili–van Handel–Volberg representation.** For a real normed space
$X$, $f : \{-1, 1\}^n \to X$, a point $x \in \{-1, 1\}^n$ and $\theta \in \mathbb{R}$, with
$s = -\cos\theta$, the vector
$$
\sum_{\xi \in \{-1, 1\}^n} w_s(\xi) \sum_{j=1}^n \delta_j(\xi)\, D_j f(x\xi),
$$
where $w_s$ is the biased product weight, $\delta_j(\xi) = (\xi_j - s)/\sqrt{1 - s^2}$ (zero when
$|s| = 1$) is the normalized biased sign, $x\xi$ is the coordinatewise product, and
$D_j f(y) = \frac{1}{2}\bigl(f(y) - f(y')\bigr)$ with $y'$ equal to $y$ with its $j$-th coordinate
negated. -/
noncomputable def ivvIntegrand {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}
    (f : (Fin n → ({-1, 1} : Set ℤ)) → X) (x : Fin n → ({-1, 1} : Set ℤ)) (θ : ℝ) : X :=
  ∑ ξ : Fin n → ({-1, 1} : Set ℤ),
    biasedWeight (-Real.cos θ) ξ • ∑ j, biasedSign (-Real.cos θ) ξ j • D j f (cubeMul x ξ)

-- Negating a sign twice gives it back.
private theorem neg_neg_sign (s : ({-1, 1} : Set ℤ)) : -(-s) = s :=
  Subtype.ext (neg_neg (s : ℤ))

-- Flipping the `j`-th coordinate is an involution of the cube.
private theorem update_update_neg {n : ℕ} (ξ : Fin n → ({-1, 1} : Set ℤ)) (j : Fin n) :
    update (update ξ j (-ξ j)) j (-(update ξ j (-ξ j)) j) = ξ := by
  rw [update_self, update_idem, neg_neg_sign, update_eq_self]

-- Flipping the `j`-th coordinate commutes with the coordinatewise product.
private theorem cubeMul_update_neg {n : ℕ} (x ξ : Fin n → ({-1, 1} : Set ℤ)) (j : Fin n) :
    cubeMul x (update ξ j (-ξ j)) = update (cubeMul x ξ) j (-(cubeMul x ξ) j) := by
  funext k
  by_cases hk : k = j
  · subst hk
    simp only [cubeMul, update_self]
    exact Subtype.ext (mul_neg _ _)
  · simp only [cubeMul, update_of_ne hk]

-- If the weights `c` change sign under the flip of the `j`-th coordinate, then summing
-- `c ξ • D j f (x ξ)` is the same as summing `c ξ • f (x ξ)`.
private theorem sum_smul_D {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}
    (f : (Fin n → ({-1, 1} : Set ℤ)) → X) (x : Fin n → ({-1, 1} : Set ℤ)) (j : Fin n)
    (c : (Fin n → ({-1, 1} : Set ℤ)) → ℝ) (hc : ∀ ξ, c (update ξ j (-ξ j)) = -c ξ) :
    ∑ ξ, c ξ • D j f (cubeMul x ξ) = ∑ ξ, c ξ • f (cubeMul x ξ) := by
  let e : (Fin n → ({-1, 1} : Set ℤ)) ≃ (Fin n → ({-1, 1} : Set ℤ)) :=
    { toFun := fun ξ ↦ update ξ j (-ξ j)
      invFun := fun ξ ↦ update ξ j (-ξ j)
      left_inv := fun ξ ↦ update_update_neg ξ j
      right_inv := fun ξ ↦ update_update_neg ξ j }
  have h : ∑ ξ, c ξ • f (cubeMul x (update ξ j (-ξ j))) = -∑ ξ, c ξ • f (cubeMul x ξ) := by
    rw [← Finset.sum_neg_distrib]
    calc ∑ ξ, c ξ • f (cubeMul x (update ξ j (-ξ j)))
        = ∑ ξ, -(c (e ξ) • f (cubeMul x (e ξ))) := by
          refine Finset.sum_congr rfl fun ξ _ ↦ ?_
          simp only [e, Equiv.coe_fn_mk, hc, neg_smul, neg_neg]
      _ = ∑ ξ, -(c ξ • f (cubeMul x ξ)) := e.sum_comp (fun ξ ↦ -(c ξ • f (cubeMul x ξ)))
  have hD : ∀ ξ, c ξ • D j f (cubeMul x ξ) = (1 / 2 : ℝ) • (c ξ • f (cubeMul x ξ)) -
      (1 / 2 : ℝ) • (c ξ • f (cubeMul x (update ξ j (-ξ j)))) := by
    intro ξ
    rw [D, cubeMul_update_neg, smul_comm, smul_sub, smul_sub]
  simp only [hD, Finset.sum_sub_distrib, ← Finset.smul_sum, h, smul_neg, sub_neg_eq_add]
  rw [← add_smul]
  norm_num

-- The product of the biased weight and the normalized biased sign, with the `j`-th factor
-- of the weight split off.
private theorem biasedWeight_mul_biasedSign {n : ℕ} (s : ℝ) (hs : s ^ 2 ≤ 1)
    (ξ : Fin n → ({-1, 1} : Set ℤ)) (j : Fin n) :
    biasedWeight s ξ * biasedSign s ξ j =
      √(1 - s ^ 2) * (signReal (ξ j) / 2 * ∏ k ∈ univ.erase j, (1 + s * signReal (ξ k)) / 2) := by
  have hr : √(1 - s ^ 2) * √(1 - s ^ 2) = 1 - s ^ 2 := Real.mul_self_sqrt (by linarith)
  have h2 := signReal_mul_self (ξ j)
  rw [biasedWeight, biasedSign, ← Finset.mul_prod_erase univ _ (mem_univ j)]
  set r := √(1 - s ^ 2)
  set P := ∏ k ∈ univ.erase j, (1 + s * signReal (ξ k)) / 2
  have key : (1 + s * signReal (ξ j)) / 2 * (signReal (ξ j) - s) =
      r * r * (signReal (ξ j) / 2) := by
    rw [hr]
    linear_combination (s / 2) * h2
  calc (1 + s * signReal (ξ j)) / 2 * P * ((signReal (ξ j) - s) / r)
      = (1 + s * signReal (ξ j)) / 2 * (signReal (ξ j) - s) / r * P := by ring
    _ = r * r / r * (signReal (ξ j) / 2 * P) := by rw [key]; ring
    _ = r * (signReal (ξ j) / 2 * P) := by rw [mul_self_div_self]

-- The integrand rewritten as a weighted sum of the values `f (x ξ)`.
private theorem ivv_sum_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}
    (f : (Fin n → ({-1, 1} : Set ℤ)) → X) (x : Fin n → ({-1, 1} : Set ℤ)) (s : ℝ)
    (hs : s ^ 2 ≤ 1) :
    ∑ ξ : Fin n → ({-1, 1} : Set ℤ),
        biasedWeight s ξ • ∑ j, biasedSign s ξ j • D j f (cubeMul x ξ) =
      ∑ ξ : Fin n → ({-1, 1} : Set ℤ),
        (√(1 - s ^ 2) *
          ∑ j, signReal (ξ j) / 2 * ∏ k ∈ univ.erase j, (1 + s * signReal (ξ k)) / 2) •
          f (cubeMul x ξ) := by
  simp only [Finset.smul_sum, smul_smul, biasedWeight_mul_biasedSign s hs, Finset.mul_sum,
    Finset.sum_smul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine sum_smul_D f x j
    (fun ξ ↦ √(1 - s ^ 2) * (signReal (ξ j) / 2 * ∏ k ∈ univ.erase j, (1 + s * signReal (ξ k)) / 2))
    fun ξ ↦ ?_
  have hP : ∏ k ∈ univ.erase j, (1 + s * signReal (update ξ j (-ξ j) k)) / 2 =
      ∏ k ∈ univ.erase j, (1 + s * signReal (ξ k)) / 2 :=
    Finset.prod_congr rfl fun k hk ↦ by rw [update_of_ne (Finset.ne_of_mem_erase hk)]
  simp only [update_self, signReal_neg, hP]
  ring

-- The derivative of the biased weight at the bias `-cos θ`.
private theorem hasDerivAt_biasedWeight {n : ℕ} (ξ : Fin n → ({-1, 1} : Set ℤ)) (θ : ℝ) :
    HasDerivAt (fun t ↦ biasedWeight (-Real.cos t) ξ)
      (Real.sin θ * ∑ j, signReal (ξ j) / 2 *
        ∏ k ∈ univ.erase j, (1 + -Real.cos θ * signReal (ξ k)) / 2) θ := by
  have h : ∀ k ∈ (univ : Finset (Fin n)),
      HasDerivAt (fun t ↦ (1 + -Real.cos t * signReal (ξ k)) / 2)
      (Real.sin θ * signReal (ξ k) / 2) θ := by
    intro k _
    have := (((Real.hasDerivAt_cos θ).neg.mul_const (signReal (ξ k))).const_add 1).div_const 2
    convert this using 1
    ring
  have := HasDerivAt.fun_finsetProd h
  simp only [biasedWeight]
  convert this using 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_mul]
  ring

-- The derivative of the antiderivative `θ ↦ ∑ ξ, biasedWeight (-cos θ) ξ • f (x ξ)`.
private theorem hasDerivAt_antideriv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} (f : (Fin n → ({-1, 1} : Set ℤ)) → X) (x : Fin n → ({-1, 1} : Set ℤ)) (θ : ℝ) :
    HasDerivAt
      (fun t ↦ ∑ ξ : Fin n → ({-1, 1} : Set ℤ), biasedWeight (-Real.cos t) ξ • f (cubeMul x ξ))
      (∑ ξ : Fin n → ({-1, 1} : Set ℤ), (Real.sin θ * ∑ j, signReal (ξ j) / 2 *
        ∏ k ∈ univ.erase j, (1 + -Real.cos θ * signReal (ξ k)) / 2) • f (cubeMul x ξ)) θ :=
  HasDerivAt.fun_sum fun ξ _ ↦ (hasDerivAt_biasedWeight ξ θ).smul_const (f (cubeMul x ξ))

-- The integrand as an explicit expression, valid for every angle.
private theorem ivvIntegrand_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}
    (f : (Fin n → ({-1, 1} : Set ℤ)) → X) (x : Fin n → ({-1, 1} : Set ℤ)) (θ : ℝ) :
    ivvIntegrand f x θ = ∑ ξ : Fin n → ({-1, 1} : Set ℤ),
      (√(1 - (-Real.cos θ) ^ 2) * ∑ j, signReal (ξ j) / 2 *
        ∏ k ∈ univ.erase j, (1 + -Real.cos θ * signReal (ξ k)) / 2) • f (cubeMul x ξ) :=
  ivv_sum_eq f x _ (by rw [neg_sq]; exact Real.cos_sq_le_one θ)

-- The integrand is continuous in the angle.
theorem continuous_ivvIntegrand {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} (f : (Fin n → ({-1, 1} : Set ℤ)) → X) (x : Fin n → ({-1, 1} : Set ℤ)) :
    Continuous (ivvIntegrand f x) := by
  rw [show ivvIntegrand f x = _ from funext (ivvIntegrand_eq f x)]
  fun_prop

-- On `[0, π]` the integrand is the derivative of the antiderivative.
private theorem ivvIntegrand_eq_deriv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} (f : (Fin n → ({-1, 1} : Set ℤ)) → X) (x : Fin n → ({-1, 1} : Set ℤ)) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi) :
    ivvIntegrand f x θ = ∑ ξ : Fin n → ({-1, 1} : Set ℤ), (Real.sin θ * ∑ j, signReal (ξ j) / 2 *
        ∏ k ∈ univ.erase j, (1 + -Real.cos θ * signReal (ξ k)) / 2) • f (cubeMul x ξ) := by
  rw [ivvIntegrand_eq, neg_sq, ← Real.sin_sq,
    Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)]

-- The biased average with bias `signReal e = ±1` is the value at `x e`.
private theorem sum_biasedWeight_const {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}
    (f : (Fin n → ({-1, 1} : Set ℤ)) → X) (x : Fin n → ({-1, 1} : Set ℤ))
    (e : ({-1, 1} : Set ℤ)) :
    ∑ ξ : Fin n → ({-1, 1} : Set ℤ), biasedWeight (signReal e) ξ • f (cubeMul x ξ) =
      f (cubeMul x fun _ ↦ e) := by
  rw [Finset.sum_eq_single (fun _ ↦ e)]
  · have h1 : biasedWeight (signReal e) (fun _ : Fin n ↦ e) = 1 := by
      rw [biasedWeight, signReal_mul_self e]
      norm_num
    rw [h1, one_smul]
  · intro ξ _ hξ
    obtain ⟨k, hk⟩ : ∃ k, ξ k ≠ e := by
      by_contra! h
      exact hξ (funext h)
    have hne : signReal (ξ k) ≠ signReal e := fun h ↦ hk (Subtype.ext (Int.cast_injective h))
    have h0 : (1 + signReal e * signReal (ξ k)) / 2 = 0 := by
      rcases signReal_eq_one_or_neg_one e with h | h <;>
        rcases signReal_eq_one_or_neg_one (ξ k) with h' | h' <;> simp_all
    rw [biasedWeight, Finset.prod_eq_zero (mem_univ k) h0, zero_smul]
  · intro h
    exact absurd (mem_univ _) h

private theorem intervalIntegrable_ivvIntegrand {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} (f : (Fin n → ({-1, 1} : Set ℤ)) → X) (x : Fin n → ({-1, 1} : Set ℤ)) :
    IntervalIntegrable (ivvIntegrand f x) volume 0 Real.pi :=
  (continuous_ivvIntegrand f x).intervalIntegrable 0 Real.pi

-- The representation `f x - f (-x) = ∫₀^π ivvIntegrand f x θ dθ`.
theorem apply_sub_apply_neg_eq_integral_ivvIntegrand {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {n : ℕ} (f : (Fin n → ({-1, 1} : Set ℤ)) → X)
    (x : Fin n → ({-1, 1} : Set ℤ)) :
    f x - f (-x) = ∫ θ in (0 : ℝ)..Real.pi, ivvIntegrand f x θ := by
  have hderiv : ∀ θ ∈ Set.uIcc 0 Real.pi, HasDerivAt
      (fun t ↦ ∑ ξ : Fin n → ({-1, 1} : Set ℤ), biasedWeight (-Real.cos t) ξ • f (cubeMul x ξ))
      (ivvIntegrand f x θ) θ := by
    intro θ hθ
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    rw [ivvIntegrand_eq_deriv f x hθ]
    exact hasDerivAt_antideriv f x θ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_ivvIntegrand f x)]
  have e1 : (cubeMul x fun _ ↦ (⟨1, by simp⟩ : ({-1, 1} : Set ℤ))) = x := by
    funext j
    exact Subtype.ext (mul_one (x j : ℤ))
  have e2 : (cubeMul x fun _ ↦ (⟨-1, by simp⟩ : ({-1, 1} : Set ℤ))) = -x := by
    funext j
    exact Subtype.ext (mul_neg_one (x j : ℤ))
  simp only [Real.cos_pi, Real.cos_zero, neg_neg]
  rw [← signReal_neg_one, sum_biasedWeight_const, e2, ← signReal_one, sum_biasedWeight_const, e1]

end RademacherEnfloType

end MathlibExt.Analysis.RademacherEnfloTypeWanted
