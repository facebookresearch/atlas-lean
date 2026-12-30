/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.AffineEquidistributionBump
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Functions with rapidly decaying Fourier transform and sums of their affine images

This file records the elementary analytic facts about the functions $f$ of Section 9 of [Guth and
Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]: $f \ge 0$ is
continuous, vanishes outside $[1/c, c]$, attains its maximum $S$, and satisfies
$|\xi|^j |\hat f(\xi)| \le A_j T^{\theta} T^j S$ for all $j \ge 0$.

* $\hat f$ is integrable, $\int |\xi| |\hat f(\xi)|\, d\xi \le \pi (|A_1| + |A_3|) T^{\theta}
  T^2 S$, and Fourier inversion holds pointwise;
* hence $f$ is Lipschitz with constant $2\pi^2 (|A_1| + |A_3|) T^{\theta + 2} S$, and the
  maximum is controlled by the mass: $S \le C T^{\theta + 2} \int f$;
* the sums of affine images $\sum_{m_1, m_2, m_3} g\bigl(\frac{m_1 u + m_3}{m_2}\bigr)$ of a
  continuous $g$ of bounded support are continuous with bounded support, and the trivial
  bound $\int (\sum f(\cdot))^2 \le 450 M^6 \int f^2$ holds.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
-/

noncomputable section

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex MeasureTheory Filter Topology
open scoped ContDiff FourierTransform Real

/-! ### The hypotheses on $f$ -/

/-- **Hypotheses of the equidistribution over affine transformations.** For reals
$c, \theta, T, S$, constants $A_j$ and a function $f$: $T \ge 1$, $f$ is continuous and
nonnegative, vanishes outside $[1/c, c]$, has maximum $S$ (attained), and
$|\xi|^j |\hat f(\xi)| \le A_j T^{\theta} T^j S$ for all $j \ge 0$ and real $\xi$. -/
public structure AffineHyp (c θ : ℝ) (A : ℕ → ℝ) (T S : ℝ) (f : ℝ → ℝ) : Prop where
  /-- The parameter $T$ satisfies $T \ge 1$. -/
  one_le : 1 ≤ T
  /-- The function $f$ is continuous. -/
  cont : Continuous f
  /-- The function $f$ is nonnegative. -/
  nonneg : ∀ u, 0 ≤ f u
  /-- The function $f$ vanishes outside $[1/c, c]$. -/
  supp : ∀ u, f u ≠ 0 → u ∈ Set.Icc c⁻¹ c
  /-- The real $S$ is an upper bound of $f$. -/
  le_sup : ∀ u, f u ≤ S
  /-- The function $f$ attains the value $S$, which is therefore its maximum. -/
  attain : ∃ u, f u = S
  /-- Fourier decay: $|\xi|^j |\hat f(\xi)| \le A_j T^{\theta} T^j S$ for every natural $j$ and
  real $\xi$. -/
  decay : ∀ (j : ℕ) (ξ : ℝ), |ξ| ^ j * ‖𝓕 (fun u : ℝ => (f u : ℂ)) ξ‖ ≤ A j * T ^ θ * T ^ j * S

/-- **Integrability of $1/(T^2 + \xi^2)$.** For real $T > 0$, the function
$\xi \mapsto 1/(T^2 + \xi^2)$ is integrable on $\mathbb{R}$. -/
public theorem integrable_one_div_sq_add_sq {T : ℝ} (hT : 0 < T) :
    Integrable fun ξ : ℝ => 1 / (T ^ 2 + ξ ^ 2) := by
  have := (integrable_inv_one_add_sq.comp_div hT.ne').const_mul (T ^ 2)⁻¹
  refine this.congr (Eventually.of_forall fun ξ => ?_)
  simp only
  field_simp

/-- **The integral of $1/(T^2 + \xi^2)$.** For $T > 0$, $\int d\xi/(T^2 + \xi^2) = \pi/T$. -/
public theorem integral_one_div_sq_add_sq {T : ℝ} (hT : 0 < T) :
    ∫ ξ : ℝ, 1 / (T ^ 2 + ξ ^ 2) = π / T := by
  have e : (fun ξ : ℝ => 1 / (T ^ 2 + ξ ^ 2)) = fun ξ => (T ^ 2)⁻¹ * (1 + (ξ / T) ^ 2)⁻¹ := by
    funext ξ
    field_simp
  rw [e, integral_const_mul, Measure.integral_comp_div (fun x : ℝ => (1 + x ^ 2)⁻¹) T,
    integral_univ_inv_one_add_sq, smul_eq_mul, abs_of_pos hT]
  field_simp

namespace AffineHyp

variable {c θ T S : ℝ} {A : ℕ → ℝ} {f : ℝ → ℝ}

/-- **Vanishing outside the support interval.** Under the hypotheses on $f$ (those of the
equidistribution over affine transformations), $f(u) = 0$ for every real $u \notin [1/c, c]$. -/
public theorem eq_zero_of_notMem (h : AffineHyp c θ A T S f) {u : ℝ} (hu : u ∉ Set.Icc c⁻¹ c) :
    f u = 0 :=
  by_contra fun h' => hu (h.supp u h')

/-- **Nonnegativity of the maximum.** Under the hypotheses on $f$, its maximum satisfies $S \ge 0$.
-/
public theorem sup_nonneg (h : AffineHyp c θ A T S f) : 0 ≤ S :=
  (h.nonneg 0).trans (h.le_sup 0)

/-- **Compact support.** Under the hypotheses on $f$, the function $f$ has compact support. -/
public theorem hasCompactSupport (h : AffineHyp c θ A T S f) : HasCompactSupport f :=
  HasCompactSupport.intro isCompact_Icc fun _ hu => h.eq_zero_of_notMem hu

/-- **Integrability of $f$.** Under the hypotheses on $f$, the function $f$ is integrable on
$\mathbb{R}$. -/
public theorem integrable (h : AffineHyp c θ A T S f) : Integrable f :=
  h.cont.integrable_of_hasCompactSupport h.hasCompactSupport

/-- **Integrability of $f^2$.** Under the hypotheses on $f$, the function $f^2$ is integrable on
$\mathbb{R}$. -/
public theorem integrable_sq (h : AffineHyp c θ A T S f) : Integrable fun u => f u ^ 2 :=
  (h.cont.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_Icc (a := c⁻¹) (b := c)) fun u hu => by
      simp [h.eq_zero_of_notMem hu])

/-- **Integrability of the complexification.** Under the hypotheses on $f$, the complex-valued
function $u \mapsto f(u)$ is integrable on $\mathbb{R}$. -/
public theorem integrable_ofReal (h : AffineHyp c θ A T S f) :
    Integrable fun u => (f u : ℂ) :=
  h.integrable.ofReal

/-- **Nonnegativity of the mass.** Under the hypotheses on $f$, $\int f \ge 0$. -/
public theorem integral_nonneg (h : AffineHyp c θ A T S f) : 0 ≤ ∫ u, f u :=
  MeasureTheory.integral_nonneg h.nonneg

/-- **The Fourier transform is bounded by the mass.** For every real $\xi$,
$|\hat f(\xi)| \le \int f$. -/
public theorem norm_fourier_le (h : AffineHyp c θ A T S f) (ξ : ℝ) :
    ‖𝓕 (fun u : ℝ => (f u : ℂ)) ξ‖ ≤ ∫ u, f u := by
  refine (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _).trans_eq ?_
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp [abs_of_nonneg (h.nonneg u)]

/-- **Mass and maximum.** If $c \ge 1$ then $\int f \le c S$. -/
public theorem integral_le (h : AffineHyp c θ A T S f) (hc : 1 ≤ c) : ∫ u, f u ≤ c * S := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc c⁻¹ c)
    fun u hu => h.eq_zero_of_notMem hu]
  have hci : 0 ≤ c⁻¹ := inv_nonneg.mpr (by linarith)
  have hcc : c⁻¹ ≤ c := (inv_le_one_of_one_le₀ hc).trans hc
  refine (setIntegral_mono_on (h.integrable.integrableOn) (integrableOn_const (by simp))
    measurableSet_Icc fun u _ => h.le_sup u).trans ?_
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith)]
  nlinarith [h.sup_nonneg]

/-- **Second moment and mass.** $\int f^2 \le S \int f$. -/
public theorem integral_sq_le (h : AffineHyp c θ A T S f) :
    ∫ u, f u ^ 2 ≤ S * ∫ u, f u := by
  rw [← integral_const_mul]
  refine integral_mono h.integrable_sq (h.integrable.const_mul S) fun u => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (h.le_sup u) (h.nonneg u)

-- A pointwise bound by an integrable rational function.
private theorem norm_fourier_le_rat (h : AffineHyp c θ A T S f) (j : ℕ) (ξ : ℝ) :
    |ξ| ^ j * ‖𝓕 (fun u : ℝ => (f u : ℂ)) ξ‖ ≤
      (|A j| + |A (j + 2)|) * T ^ θ * T ^ (j + 2) * S / (T ^ 2 + ξ ^ 2) := by
  have hT : 0 < T := by linarith [h.one_le]
  have hS := h.sup_nonneg
  have hTθ : 0 < T ^ θ := Real.rpow_pos_of_pos hT θ
  have hpos : 0 < T ^ 2 + ξ ^ 2 := by positivity
  rw [le_div_iff₀ hpos]
  have h1 := h.decay j ξ
  have h2 := h.decay (j + 2) ξ
  have e : |ξ| ^ (j + 2) = |ξ| ^ j * ξ ^ 2 := by rw [pow_add, sq_abs]
  rw [e] at h2
  have h1' : |ξ| ^ j * ‖𝓕 (fun u : ℝ => (f u : ℂ)) ξ‖ ≤ |A j| * T ^ θ * T ^ j * S :=
    h1.trans (by gcongr; exact le_abs_self _)
  have h2' : |ξ| ^ j * ξ ^ 2 * ‖𝓕 (fun u : ℝ => (f u : ℂ)) ξ‖ ≤
      |A (j + 2)| * T ^ θ * T ^ (j + 2) * S :=
    h2.trans (by gcongr; exact le_abs_self _)
  have : (|A j| + |A (j + 2)|) * T ^ θ * T ^ (j + 2) * S =
      T ^ 2 * (|A j| * T ^ θ * T ^ j * S) + |A (j + 2)| * T ^ θ * T ^ (j + 2) * S := by ring
  rw [this]
  nlinarith [mul_le_mul_of_nonneg_left h1' (sq_nonneg T)]

private theorem integrable_pow_mul_fourier (h : AffineHyp c θ A T S f) (j : ℕ) :
    Integrable fun ξ : ℝ => |ξ| ^ j * ‖𝓕 (fun u : ℝ => (f u : ℂ)) ξ‖ := by
  have hT : 0 < T := by linarith [h.one_le]
  have hcont : Continuous (𝓕 (fun u : ℝ => (f u : ℂ))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by fun_prop) h.integrable_ofReal
  refine ((integrable_one_div_sq_add_sq hT).const_mul
    ((|A j| + |A (j + 2)|) * T ^ θ * T ^ (j + 2) * S)).mono'
    ((continuous_abs.pow j).mul hcont.norm).aestronglyMeasurable
    (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_one_div]
  exact norm_fourier_le_rat h j ξ

/-- **Integrability of $\hat f$.** Under the hypotheses on $f$, its Fourier transform $\hat f$ is
integrable on $\mathbb{R}$. -/
public theorem integrable_fourier (h : AffineHyp c θ A T S f) :
    Integrable (𝓕 (fun u : ℝ => (f u : ℂ))) := by
  have := integrable_pow_mul_fourier h 0
  simp only [pow_zero, one_mul] at this
  exact (integrable_norm_iff (VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (by fun_prop) h.integrable_ofReal).aestronglyMeasurable).mp this

/-- **First moment of $\hat f$.**
$\int |\xi| |\hat f(\xi)|\, d\xi \le \pi (|A_1| + |A_3|) T^{\theta} T^2 S$. -/
public theorem integral_abs_mul_fourier_le (h : AffineHyp c θ A T S f) :
    ∫ ξ, |ξ| * ‖𝓕 (fun u : ℝ => (f u : ℂ)) ξ‖ ≤ π * (|A 1| + |A 3|) * T ^ θ * T ^ 2 * S := by
  have hT : 0 < T := by linarith [h.one_le]
  calc ∫ ξ, |ξ| * ‖𝓕 (fun u : ℝ => (f u : ℂ)) ξ‖
      ≤ ∫ ξ, (|A 1| + |A 3|) * T ^ θ * T ^ 3 * S * (1 / (T ^ 2 + ξ ^ 2)) := by
        refine integral_mono (by simpa using integrable_pow_mul_fourier h 1)
          ((integrable_one_div_sq_add_sq hT).const_mul _) fun ξ => ?_
        have := norm_fourier_le_rat h 1 ξ
        rw [pow_one] at this
        rw [mul_one_div]
        exact this
    _ = π * (|A 1| + |A 3|) * T ^ θ * T ^ 2 * S := by
        rw [integral_const_mul, integral_one_div_sq_add_sq hT]
        field_simp

/-- **Fourier inversion for $f$.** For every real $u$,
$f(u) = \int \hat f(\xi) e^{2\pi i \xi u}\, d\xi$. -/
public theorem inversion (h : AffineHyp c θ A T S f) (u : ℝ) :
    (f u : ℂ) = ∫ ξ : ℝ, cexp (((2 * π * (ξ * u) : ℝ) : ℂ) * I) *
      𝓕 (fun u : ℝ => (f u : ℂ)) ξ := by
  have := congrFun (Continuous.fourierInv_fourier_eq (f := fun u : ℝ => (f u : ℂ))
    (continuous_ofReal.comp h.cont) h.integrable_ofReal
      h.integrable_fourier) u
  rw [← this, Real.fourierInv_eq']
  simp [mul_comm]

private theorem norm_cexp_sub_cexp_le (a b : ℝ) :
    ‖cexp ((a : ℂ) * I) - cexp ((b : ℂ) * I)‖ ≤ |a - b| := by
  have e : cexp ((a : ℂ) * I) - cexp ((b : ℂ) * I) =
      cexp ((b : ℂ) * I) * (cexp (I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa using Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)

/-- **Lipschitz bound.** For all real $u, v$,
$|f(u) - f(v)| \le 2\pi^2 (|A_1| + |A_3|) T^{\theta} T^2 S\, |u - v|$. -/
public theorem lipschitz (h : AffineHyp c θ A T S f) (u v : ℝ) :
    |f u - f v| ≤ 2 * π ^ 2 * (|A 1| + |A 3|) * T ^ θ * T ^ 2 * S * |u - v| := by
  set F := 𝓕 (fun u : ℝ => (f u : ℂ))
  have hint : ∀ x : ℝ, Integrable fun ξ : ℝ => cexp (((2 * π * (ξ * x) : ℝ) : ℂ) * I) * F ξ :=
    fun x => h.integrable_fourier.bdd_mul (c := 1)
      (by fun_prop) (Eventually.of_forall fun ξ => by
        rw [Complex.norm_exp_ofReal_mul_I])
  have e : ((f u - f v : ℝ) : ℂ) = ∫ ξ : ℝ, (cexp (((2 * π * (ξ * u) : ℝ) : ℂ) * I) -
      cexp (((2 * π * (ξ * v) : ℝ) : ℂ) * I)) * F ξ := by
    push_cast
    rw [h.inversion u, h.inversion v, ← integral_sub (hint u) (hint v)]
    simp_rw [sub_mul]
    push_cast
    rfl
  have key : |f u - f v| ≤ ∫ ξ : ℝ, 2 * π * |u - v| * (|ξ| * ‖F ξ‖) := by
    have ea : |f u - f v| = ‖((f u - f v : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [ea, e]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun _ => norm_nonneg _)
      ((integrable_pow_mul_fourier h 1).const_mul (2 * π * |u - v|) |>.congr
        (Eventually.of_forall fun ξ => by simp [F]))
      (Eventually.of_forall fun ξ => ?_))
    simp only
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_right (norm_cexp_sub_cexp_le _ _) (norm_nonneg _)).trans
      (le_of_eq ?_)
    rw [show 2 * π * (ξ * u) - 2 * π * (ξ * v) = (2 * π) * ξ * (u - v) by ring, abs_mul,
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    ring
  refine key.trans ?_
  rw [integral_const_mul]
  have := h.integral_abs_mul_fourier_le
  have hπ : 0 ≤ 2 * π * |u - v| := by positivity
  calc 2 * π * |u - v| * ∫ ξ, |ξ| * ‖F ξ‖
      ≤ 2 * π * |u - v| * (π * (|A 1| + |A 3|) * T ^ θ * T ^ 2 * S) :=
        mul_le_mul_of_nonneg_left this hπ
    _ = 2 * π ^ 2 * (|A 1| + |A 3|) * T ^ θ * T ^ 2 * S * |u - v| := by ring

/-- **The maximum is controlled by the mass.** If $\theta \ge 0$ then, with
$\Lambda = 2\pi^2 (|A_1| + |A_3|)$, $S \le 2 (\Lambda + 1) T^{\theta} T^2 \int f$. -/
public theorem sup_le_mul_integral (h : AffineHyp c θ A T S f) (hθ : 0 ≤ θ) :
    S ≤ 2 * (2 * π ^ 2 * (|A 1| + |A 3|) + 1) * T ^ θ * T ^ 2 * ∫ u, f u := by
  obtain ⟨u₀, hu₀⟩ := h.attain
  set K := 2 * π ^ 2 * (|A 1| + |A 3|) with hK
  have hK0 : 0 ≤ K := by positivity
  have hTθ : 1 ≤ T ^ θ := Real.one_le_rpow h.one_le hθ
  have hT2 : 1 ≤ T ^ 2 := one_le_pow₀ h.one_le
  set Λ := (K + 1) * T ^ θ * T ^ 2 with hΛ
  have hP : 1 ≤ T ^ θ * T ^ 2 := one_le_mul_of_one_le_of_one_le hTθ hT2
  have hΛ1 : 1 ≤ Λ := by
    rw [hΛ, mul_assoc]
    nlinarith
  have hKΛ : K * T ^ θ * T ^ 2 ≤ Λ := by
    rw [hΛ, mul_assoc, mul_assoc]
    nlinarith
  set r := 1 / (2 * Λ) with hr
  have hr0 : 0 < r := by positivity
  have hS := h.sup_nonneg
  have hlow : ∀ u ∈ Set.Icc (u₀ - r) (u₀ + r), S / 2 ≤ f u := by
    intro u hu
    have hl := h.lipschitz u u₀
    have hur : |u - u₀| ≤ r := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [hu₀] at hl
    have h1 : K * T ^ θ * T ^ 2 * S * |u - u₀| ≤ Λ * S * r :=
      calc K * T ^ θ * T ^ 2 * S * |u - u₀| ≤ Λ * S * |u - u₀| := by gcongr
        _ ≤ Λ * S * r := by gcongr
    have h2 : Λ * S * r = S / 2 := by
      rw [hr]
      field_simp
    have := (abs_le.mp hl).1
    linarith
  have hset := setIntegral_ge_of_const_le (μ := volume) measurableSet_Icc (by simp) hlow
    h.integrable.integrableOn
  rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul] at hset
  have hle : ∫ u in Set.Icc (u₀ - r) (u₀ + r), f u ≤ ∫ u, f u :=
    setIntegral_le_integral h.integrable (Eventually.of_forall h.nonneg)
  have e : S = 2 * Λ * ((u₀ + r - (u₀ - r)) * (S / 2)) := by
    rw [hr]
    field_simp
    ring
  calc S = 2 * Λ * ((u₀ + r - (u₀ - r)) * (S / 2)) := e
    _ ≤ 2 * Λ * ∫ u, f u := by gcongr; exact hset.trans hle
    _ = 2 * (K + 1) * T ^ θ * T ^ 2 * ∫ u, f u := by rw [hΛ]; ring

end AffineHyp

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
