/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ReverseMinkowski.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# The Gaussian weight and the Gaussian measure of sets

This file collects the basic facts about the Gaussian weight
`gaussWeight s x = exp (-π ‖x‖² / s²)` and the Gaussian measure
`gaussMass s S = ∫_S s⁻ⁿ exp (-π ‖x‖² / s²) dx` that the proof of the reverse Minkowski theorem
of Regev and Stephens-Davidowitz (not read; unverified) uses.

## Main results

* `gaussWeight_pos`, `gaussWeight_le_one`, `continuous_gaussWeight`: pointwise facts;
* `integrable_exp_neg_mul_sq_norm` and `integral_exp_neg_pi_mul_sq_norm`: the Gaussian
  `x ↦ exp (-b ‖x‖²)` is integrable for `b > 0`, and `exp (-π ‖x‖²)` has integral `1`;
* `integral_gaussWeight`: `∫ gaussWeight s x dx = sⁿ` for `s > 0`;
* `gaussMass_eq_setIntegral`: `gaussMass s S = ∫_{s⁻¹ S} exp (-π ‖x‖²) dx` for `s > 0`;
* `gaussMass_univ`, `gaussMass_nonneg`, `gaussMass_le_one`: for `s > 0` the Gaussian measure is a
  probability measure;
* `gaussMass_antitone`: for a convex set containing `0`, `s ↦ gaussMass s K` is antitone on
  `(0, ∞)`.

## References

* O. Regev, N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics 199(1),
  2024; arXiv:1611.05979v6, Sections 2.1 and 4 (numbering of arXiv v6) (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.GeometryOfNumbers

set_option autoImplicit false

open Module Real MeasureTheory Set
open scoped Pointwise

section Norm

variable {E : Type*} [NormedAddCommGroup E]

/-- Let $E$ be a normed abelian group (for example a real inner product space), $s$ a real number
and $x \in E$. Then $\rho_s(x) > 0$, where $\rho_s(x) = e^{-\pi \lVert x\rVert^2/s^2}$ is the
Gaussian weight (equal to $1$ for $s = 0$, by the convention $a/0 = 0$). -/
theorem gaussWeight_pos (s : ℝ) (x : E) : 0 < gaussWeight s x :=
  Real.exp_pos _

/-- Let $E$ be a normed abelian group (for example a real inner product space), $s$ a real number
and $x \in E$. Then $\rho_s(x) \ge 0$, where $\rho_s(x) = e^{-\pi \lVert x\rVert^2/s^2}$ is the
Gaussian weight (equal to $1$ for $s = 0$, by the convention $a/0 = 0$). -/
theorem gaussWeight_nonneg (s : ℝ) (x : E) : 0 ≤ gaussWeight s x :=
  (gaussWeight_pos s x).le

/-- Let $E$ be a normed abelian group (for example a real inner product space), $s$ a real number
and $x \in E$. Then $\rho_s(x) \le 1$, where $\rho_s(x) = e^{-\pi \lVert x\rVert^2/s^2}$ is the
Gaussian weight (equal to $1$ for $s = 0$, by the convention $a/0 = 0$). -/
theorem gaussWeight_le_one (s : ℝ) (x : E) : gaussWeight s x ≤ 1 := by
  unfold gaussWeight
  rw [Real.exp_le_one_iff]
  have : 0 ≤ π * ‖x‖ ^ 2 / s ^ 2 := by positivity
  have e : -π * ‖x‖ ^ 2 / s ^ 2 = -(π * ‖x‖ ^ 2 / s ^ 2) := by ring
  linarith

/-- Let $E$ be a normed abelian group (for example a real inner product space) and $s$ a real
number. Then $\rho_s(0) = 1$, where $\rho_s(x) = e^{-\pi \lVert x\rVert^2/s^2}$ is the Gaussian
weight (equal to $1$ for $s = 0$, by the convention $a/0 = 0$). -/
@[simp]
theorem gaussWeight_zero (s : ℝ) : gaussWeight s (0 : E) = 1 := by
  simp [gaussWeight]

/-- Let $E$ be a normed abelian group (for example a real inner product space), $x \in E$ and
$0 < s \le s'$. Then $\rho_s(x) \le \rho_{s'}(x)$, where $\rho_s(x) = e^{-\pi \lVert x\rVert^2/s^2}$
is the Gaussian weight. -/
theorem gaussWeight_le_gaussWeight_of_le {s s' : ℝ} (hs : 0 < s) (hss' : s ≤ s') (x : E) :
    gaussWeight s x ≤ gaussWeight s' x := by
  unfold gaussWeight
  apply Real.exp_le_exp.mpr
  have h1 : 0 ≤ π * ‖x‖ ^ 2 := by positivity
  have h2 : s ^ 2 ≤ s' ^ 2 := pow_le_pow_left₀ hs.le hss' 2
  have h3 : π * ‖x‖ ^ 2 / s' ^ 2 ≤ π * ‖x‖ ^ 2 / s ^ 2 :=
    div_le_div_of_nonneg_left h1 (by positivity) h2
  have h4 : ∀ t : ℝ, -π * ‖x‖ ^ 2 / t = -(π * ‖x‖ ^ 2 / t) := fun t => by ring
  rw [h4, h4]
  exact neg_le_neg h3

/-- Let $E$ be a normed abelian group (for example a real inner product space), $s$ a real number
and $x, y \in E$ with $\lVert x\rVert \le \lVert y\rVert$. Then $\rho_s(y) \le \rho_s(x)$, where
$\rho_s(x) = e^{-\pi \lVert x\rVert^2/s^2}$ is the Gaussian weight (equal to $1$ for $s = 0$, by the
convention $a/0 = 0$). -/
theorem gaussWeight_le_of_norm_le (s : ℝ) {x y : E} (h : ‖x‖ ≤ ‖y‖) :
    gaussWeight s y ≤ gaussWeight s x := by
  unfold gaussWeight
  refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ (sq_nonneg s))
  have hsq : ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [Real.pi_pos]

/-- Let $E$ be a normed abelian group (for example a real inner product space) and $s$ a real
number. Then $x \mapsto \rho_s(x)$ is continuous on $E$, where
$\rho_s(x) = e^{-\pi \lVert x\rVert^2/s^2}$ is the Gaussian weight (equal to $1$ for $s = 0$, by the
convention $a/0 = 0$). -/
theorem continuous_gaussWeight (s : ℝ) : Continuous (gaussWeight s : E → ℝ) := by
  unfold gaussWeight
  fun_prop

end Norm

section Integral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Let $E$ be a finite-dimensional real inner product space, with its volume measure, and let
$b > 0$. Then $x \mapsto e^{-b \lVert x\rVert^2}$ is integrable on $E$. -/
theorem integrable_exp_neg_mul_sq_norm {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : E => rexp (-b * ‖x‖ ^ 2)) :=
  Integrable.of_integral_ne_zero (by
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
    exact (rpow_pos_of_pos (div_pos pi_pos hb) _).ne')

/-- Let $E$ be a finite-dimensional real inner product space, with its volume measure. Then
$\int_E e^{-\pi \lVert x\rVert^2}\,dx = 1$. -/
theorem integral_exp_neg_pi_mul_sq_norm : ∫ x : E, rexp (-π * ‖x‖ ^ 2) = 1 := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm pi_pos, div_self pi_ne_zero, one_rpow]

/-- Let $E$ be a real inner product space of finite dimension $n$, with its volume measure, and let
$s > 0$. Then $\int_E e^{-\pi \lVert x\rVert^2/s^2}\,dx = s^n$. -/
theorem integral_gaussWeight {s : ℝ} (hs : 0 < s) :
    ∫ x : E, gaussWeight s x = s ^ finrank ℝ E := by
  have hb : 0 < π / s ^ 2 := by positivity
  have hfun : (fun x : E => gaussWeight s x) = fun x : E => rexp (-(π / s ^ 2) * ‖x‖ ^ 2) := by
    funext x
    unfold gaussWeight
    congr 1
    ring
  rw [hfun, GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  have h : π / (π / s ^ 2) = s ^ 2 := by
    have := Real.pi_pos.ne'
    have := hs.ne'
    field_simp
  rw [h, ← Real.rpow_two, ← Real.rpow_mul hs.le, ← Real.rpow_natCast]
  congr 1
  ring

/-- Let $E$ be a finite-dimensional real inner product space, with its volume measure, and let
$s > 0$. Then $x \mapsto e^{-\pi \lVert x\rVert^2/s^2}$ is integrable on $E$. -/
theorem integrable_gaussWeight {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : E => gaussWeight s x) :=
  Integrable.of_integral_ne_zero (by rw [integral_gaussWeight hs]; positivity)

/-- **Gaussian measure by change of variables.** Let $E$ be a finite-dimensional real inner product
space, with its volume measure, let $S \subseteq E$ be any subset and $s > 0$. Then
$\gamma_s(S) = \int_{S/s} e^{-\pi \lVert x\rVert^2}\,dx$, where $S/s = \{x/s : x \in S\}$ and
$\gamma_s(S) = s^{-n} \int_S e^{-\pi \lVert x\rVert^2/s^2}\,dx$ is the Gaussian measure of $S$, with
$n = \dim E$. -/
theorem gaussMass_eq_setIntegral {s : ℝ} (hs : 0 < s) (S : Set E) :
    gaussMass s S = ∫ x in s⁻¹ • S, rexp (-π * ‖x‖ ^ 2) := by
  have hs0 : s⁻¹ ≠ 0 := inv_ne_zero hs.ne'
  have he : MeasurableEmbedding (fun x : E ↦ s⁻¹ • x) :=
    (Homeomorph.smulOfNeZero s⁻¹ hs0).measurableEmbedding
  have hpre : (fun x : E ↦ s⁻¹ • x) ⁻¹' (s⁻¹ • S) = S := by
    rw [Set.preimage_smul₀ hs0, smul_smul, inv_mul_cancel₀ hs0, one_smul]
  have key := he.setIntegral_map (μ := volume) (fun y : E ↦ rexp (-π * ‖y‖ ^ 2)) (s⁻¹ • S)
  rw [hpre, Measure.map_addHaar_smul (μ := volume) hs0, Measure.restrict_smul,
    integral_smul_measure] at key
  have h1 : ∀ x : E, (s ^ Module.finrank ℝ E)⁻¹ * gaussWeight s x =
      (s ^ Module.finrank ℝ E)⁻¹ * rexp (-π * ‖s⁻¹ • x‖ ^ 2) := by
    intro x
    rw [gaussWeight, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs]
    congr 2
    ring
  rw [gaussMass]
  simp_rw [h1]
  rw [integral_const_mul, ← key, ENNReal.toReal_ofReal (abs_nonneg _), inv_pow, inv_inv,
    abs_of_pos (pow_pos hs _), smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (pow_pos hs _).ne',
    one_mul]

/-- Let $E$ be a finite-dimensional real inner product space, with its volume measure, and let
$s > 0$. Then $\gamma_s(E) = 1$, where
$\gamma_s(S) = s^{-n} \int_S e^{-\pi \lVert x\rVert^2/s^2}\,dx$ is the Gaussian measure of a set
$S \subseteq E$, with $n = \dim E$ and $dx$ the volume measure of $E$. -/
theorem gaussMass_univ {s : ℝ} (hs : 0 < s) : gaussMass s (univ : Set E) = 1 := by
  rw [gaussMass_eq_setIntegral hs, Set.smul_set_univ₀ (inv_ne_zero hs.ne'), Measure.restrict_univ,
    integral_exp_neg_pi_mul_sq_norm]

/-- Let $E$ be a finite-dimensional real inner product space, with its volume measure, let $s > 0$
and let $S \subseteq E$ be any subset. Then $\gamma_s(S) \ge 0$, where
$\gamma_s(S) = s^{-n} \int_S e^{-\pi \lVert x\rVert^2/s^2}\,dx$ is the Gaussian measure of a set
$S \subseteq E$, with $n = \dim E$ and $dx$ the volume measure of $E$. -/
theorem gaussMass_nonneg {s : ℝ} (hs : 0 < s) (S : Set E) : 0 ≤ gaussMass s S := by
  rw [gaussMass_eq_setIntegral hs]
  exact integral_nonneg fun _ ↦ (exp_pos _).le

/-- Let $E$ be a finite-dimensional real inner product space, with its volume measure, let $s > 0$
and let $S \subseteq E$ be any subset. Then $\gamma_s(S) \le 1$, where
$\gamma_s(S) = s^{-n} \int_S e^{-\pi \lVert x\rVert^2/s^2}\,dx$ is the Gaussian measure of a set
$S \subseteq E$, with $n = \dim E$ and $dx$ the volume measure of $E$. -/
theorem gaussMass_le_one {s : ℝ} (hs : 0 < s) (S : Set E) : gaussMass s S ≤ 1 := by
  rw [gaussMass_eq_setIntegral hs]
  exact (setIntegral_le_integral (integrable_exp_neg_mul_sq_norm pi_pos)
    (ae_of_all _ fun _ ↦ (exp_pos _).le)).trans_eq integral_exp_neg_pi_mul_sq_norm

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma smul_subset_smul_of_le [NormedSpace ℝ E] {K : Set E} (hK : Convex ℝ K)
    (h0 : (0 : E) ∈ K) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : a • K ⊆ b • K := by
  rintro _ ⟨k, hk, rfl⟩
  have hb : 0 < b := ha.trans_le hab
  have hk' : (a / b) • k ∈ K :=
    hK.smul_mem_of_zero_mem h0 hk ⟨div_nonneg ha.le hb.le, (div_le_one hb).2 hab⟩
  refine ⟨(a / b) • k, hk', ?_⟩
  simp only [smul_smul]
  congr 1
  field_simp

/-- **Monotonicity of the Gaussian measure in the parameter.** Let $E$ be a finite-dimensional real
inner product space, with its volume measure, and let $K \subseteq E$ be a convex set with $0 \in
K$. Then $s \mapsto \gamma_s(K)$ is non-increasing on $(0, \infty)$: $\gamma_{s'}(K) \le
\gamma_s(K)$ whenever $0 < s \le s'$, where $\gamma_s(S) = s^{-n} \int_S e^{-\pi \lVert
x\rVert^2/s^2}\,dx$ is the Gaussian measure of a set $S \subseteq E$, with $n = \dim E$ and $dx$ the
volume measure of $E$. -/
theorem gaussMass_antitone {K : Set E} (hK : Convex ℝ K) (h0 : (0 : E) ∈ K) :
    AntitoneOn (fun s ↦ gaussMass s K) (Ioi 0) := by
  intro s hs s' hs' hss'
  simp only
  rw [gaussMass_eq_setIntegral hs', gaussMass_eq_setIntegral hs]
  exact setIntegral_mono_set (integrable_exp_neg_mul_sq_norm pi_pos).integrableOn
    (ae_of_all _ fun _ ↦ (exp_pos _).le)
    (ae_of_all _ fun _ hx ↦ smul_subset_smul_of_le hK h0 (inv_pos.2 hs')
      ((inv_le_inv₀ hs' hs).2 hss') hx)

end Integral

end MathlibExt.GeometryOfNumbers
