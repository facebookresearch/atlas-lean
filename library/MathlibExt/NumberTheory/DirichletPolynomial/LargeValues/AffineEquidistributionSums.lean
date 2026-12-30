/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.AffineEquidistributionBasic
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Sums of affine images

For a function $g$ and natural numbers $M_1, M_2, M_3$ let
$$\Sigma_g(u) = \sum_{M_1 < |m_1| \le 2M_1} \sum_{M_2 < m_2 \le 2M_2} \sum_{|m_3| \le M_3}
g\Bigl(\frac{m_1 u + m_3}{m_2}\Bigr),$$
so that the integral studied in Section 9 of [Guth and Maynard, *New large value estimates for
Dirichlet polynomials*][guth2024largevalues] is $\int \Sigma_g(u)^2\, du$. This file proves
that $\Sigma_g$ is continuous with bounded support when $g$ is, that it is monotone in $g$ and
in $M_3$, the change of variables
$\int g\bigl(\frac{m_1 u + m_3}{m_2}\bigr) du = \bigl|\frac{m_2}{m_1}\bigr| \int g$, and the
trivial bound $\int \Sigma_f^2 \le 450 M^6 \int f^2$ for $M_1, M_2, M_3 \le M$.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
-/

noncomputable section

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex MeasureTheory Filter Topology
open scoped ContDiff FourierTransform Real

/-- **Sum of affine images.** For a function $g$, natural numbers $M_1, M_2, M_3$ and real
$u$, the sum of $g\bigl(\frac{m_1 u + m_3}{m_2}\bigr)$ over $M_1 < |m_1| \le 2M_1$,
$M_2 < m_2 \le 2M_2$ and $|m_3| \le M_3$. -/
@[expose] public def affineSum (g : ℝ → ℝ) (M₁ M₂ M₃ : ℕ) (u : ℝ) : ℝ :=
  ∑ m₁ ∈ (Finset.Icc (-(2 * M₁ : ℤ)) (2 * M₁)).filter (fun m => (M₁ : ℤ) < |m|),
    ∑ m₂ ∈ Finset.Ioc M₂ (2 * M₂), ∑ m₃ ∈ Finset.Icc (-(M₃ : ℤ)) M₃,
      g ((m₁ * u + m₃) / m₂)

/-- **The integral of squared sums of affine images.** For a function $g$ and natural
$M_1, M_2, M_3$, the integral $\int \bigl(\sum_{M_1 < |m_1| \le 2M_1} \sum_{M_2 < m_2 \le 2M_2}
\sum_{|m_3| \le M_3} g\bigl(\frac{m_1 u + m_3}{m_2}\bigr)\bigr)^2\, du$ is the integral of the
square of the sum of affine images $u \mapsto \sum_{M_1 < |m_1| \le 2M_1} \sum_{M_2 < m_2 \le 2M_2}
\sum_{|m_3| \le M_3} g\bigl(\frac{m_1 u + m_3}{m_2}\bigr)$. -/
public theorem affineIntegral_eq (g : ℝ → ℝ) (M₁ M₂ M₃ : ℕ) :
    affineIntegral g M₁ M₂ M₃ = ∫ u, affineSum g M₁ M₂ M₃ u ^ 2 := rfl

/-- **Elements of the dyadic shell.** For natural $M_1$, every integer $m$ with $|m| \le 2M_1$ and
$|m| > M_1$ satisfies $M_1 < |m| \le 2M_1$ as a real number. -/
public theorem mem_dyadicShell {M₁ : ℕ} {m : ℤ}
    (hm : m ∈ (Finset.Icc (-(2 * M₁ : ℤ)) (2 * M₁)).filter (fun m => (M₁ : ℤ) < |m|)) :
    (M₁ : ℝ) < |(m : ℝ)| ∧ |(m : ℝ)| ≤ 2 * M₁ := by
  rw [Finset.mem_filter, Finset.mem_Icc] at hm
  refine ⟨by exact_mod_cast hm.2, ?_⟩
  have : |m| ≤ 2 * M₁ := abs_le.mpr hm.1
  exact_mod_cast this

/-- **Size of the dyadic shell.** For natural $M_1$, at most $4M_1 + 1$ integers $m$ satisfy
$M_1 < |m| \le 2M_1$. -/
public theorem card_dyadicShell_le (M₁ : ℕ) :
    (((Finset.Icc (-(2 * M₁ : ℤ)) (2 * M₁)).filter (fun m => (M₁ : ℤ) < |m|)).card : ℝ) ≤
      4 * M₁ + 1 := by
  have h := Finset.card_filter_le (Finset.Icc (-(2 * M₁ : ℤ)) (2 * M₁))
    (fun m => (M₁ : ℤ) < |m|)
  rw [Int.card_Icc] at h
  have e : (2 * (M₁ : ℤ) + 1 - -(2 * M₁)).toNat = 4 * M₁ + 1 := by omega
  rw [e] at h
  exact_mod_cast h

/-- **Size of a symmetric interval of integers.** For natural $M_3$, exactly $2M_3 + 1$ integers $m$
satisfy $|m| \le M_3$. -/
public theorem card_Icc_int_le (M₃ : ℕ) :
    ((Finset.Icc (-(M₃ : ℤ)) M₃).card : ℝ) = 2 * M₃ + 1 := by
  rw [Int.card_Icc]
  have e : ((M₃ : ℤ) + 1 - -(M₃ : ℤ)).toNat = 2 * M₃ + 1 := by omega
  rw [e]
  push_cast
  ring

/-- **Continuity of sums of affine images.** For a continuous function $g$ and natural
$M_1, M_2, M_3$, the sum of affine images $u \mapsto \sum_{M_1 < |m_1| \le 2M_1}
\sum_{M_2 < m_2 \le 2M_2} \sum_{|m_3| \le M_3} g\bigl(\frac{m_1 u + m_3}{m_2}\bigr)$ is continuous.
-/
public theorem continuous_affineSum {g : ℝ → ℝ} (hg : Continuous g) (M₁ M₂ M₃ : ℕ) :
    Continuous (affineSum g M₁ M₂ M₃) := by
  unfold affineSum
  fun_prop

/-- **Bounded support of sums of affine images.** If $g$ vanishes outside $[-R, R]$, $R \ge 0$,
then the sum of affine images vanishes for $|u| > 2RM_2 + M_3$. -/
public theorem affineSum_eq_zero {g : ℝ → ℝ} {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ x, R < |x| → g x = 0) (M₁ M₂ M₃ : ℕ) {u : ℝ}
    (hu : 2 * R * M₂ + M₃ < |u|) : affineSum g M₁ M₂ M₃ u = 0 := by
  unfold affineSum
  refine Finset.sum_eq_zero fun m₁ hm₁ => Finset.sum_eq_zero fun m₂ hm₂ =>
    Finset.sum_eq_zero fun m₃ hm₃ => hR _ ?_
  obtain ⟨h1, -⟩ := mem_dyadicShell hm₁
  rw [Finset.mem_Ioc] at hm₂
  rw [Finset.mem_Icc] at hm₃
  have hm₂0 : (0 : ℝ) < m₂ := by exact_mod_cast (by omega : 0 < m₂)
  have hm₂le : (m₂ : ℝ) ≤ 2 * M₂ := by exact_mod_cast hm₂.2
  have hm₁ : (1 : ℝ) ≤ |(m₁ : ℝ)| := by
    have : (0 : ℝ) ≤ M₁ := Nat.cast_nonneg _
    have h1' : (M₁ : ℝ) + 1 ≤ |(m₁ : ℝ)| := by
      have : (M₁ : ℤ) + 1 ≤ |m₁| := by
        have := (Finset.mem_filter.mp hm₁).2
        omega
      exact_mod_cast this
    linarith
  have hm₃ : |(m₃ : ℝ)| ≤ M₃ := by
    have : |m₃| ≤ M₃ := abs_le.mpr hm₃
    exact_mod_cast this
  rw [abs_div, abs_of_pos hm₂0, lt_div_iff₀ hm₂0]
  have : |(m₁ : ℝ) * u + m₃| ≥ |(m₁ : ℝ) * u| - |(m₃ : ℝ)| := by
    have := abs_add_le ((m₁ : ℝ) * u + m₃) (-(m₃ : ℝ))
    simp only [add_neg_cancel_right, abs_neg] at this
    linarith
  rw [abs_mul] at this
  have hRm : R * m₂ ≤ 2 * R * M₂ := by nlinarith
  nlinarith [abs_nonneg u]

/-- **Integrability of squared sums of affine images.** If $g$ is continuous and vanishes
outside $[-R, R]$ with $R \ge 0$, the square of the sum of affine images is integrable. -/
public theorem integrable_affineSum_sq {g : ℝ → ℝ} (hg : Continuous g) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ x, R < |x| → g x = 0) (M₁ M₂ M₃ : ℕ) :
    Integrable fun u => affineSum g M₁ M₂ M₃ u ^ 2 := by
  refine ((continuous_affineSum hg M₁ M₂ M₃).pow 2).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_Icc (a := -(2 * R * M₂ + M₃))
    (b := 2 * R * M₂ + M₃)) fun u hu => ?_
  have : 2 * R * M₂ + M₃ < |u| := by
    by_contra h
    push Not at h
    exact hu (abs_le.mp h)
  simp [affineSum_eq_zero hR0 hR M₁ M₂ M₃ this]

/-- **Nonnegativity of sums of affine images.** For a function $g \ge 0$, natural $M_1, M_2, M_3$
and real $u$, the sum of affine images $\sum_{M_1 < |m_1| \le 2M_1} \sum_{M_2 < m_2 \le 2M_2}
\sum_{|m_3| \le M_3} g\bigl(\frac{m_1 u + m_3}{m_2}\bigr)$ is nonnegative. -/
public theorem affineSum_nonneg {g : ℝ → ℝ} (hg : ∀ x, 0 ≤ g x) (M₁ M₂ M₃ : ℕ) (u : ℝ) :
    0 ≤ affineSum g M₁ M₂ M₃ u :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hg _

/-- **Monotonicity of sums of affine images in the function.** If $g \le h$ pointwise then, for
natural $M_1, M_2, M_3$ and real $u$, the sum of affine images $\sum_{M_1 < |m_1| \le 2M_1}
\sum_{M_2 < m_2 \le 2M_2} \sum_{|m_3| \le M_3} g\bigl(\frac{m_1 u + m_3}{m_2}\bigr)$ is at most the
same sum for $h$. -/
public theorem affineSum_mono {g h : ℝ → ℝ} (hgh : ∀ x, g x ≤ h x) (M₁ M₂ M₃ : ℕ) (u : ℝ) :
    affineSum g M₁ M₂ M₃ u ≤ affineSum h M₁ M₂ M₃ u :=
  Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => hgh _

/-- **Monotonicity of sums of affine images in the range of $m_3$.** For a function $g \ge 0$,
natural $M_1, M_2$, natural $M_3 \le M_3'$ and real $u$, the sum of affine images
$\sum_{M_1 < |m_1| \le 2M_1} \sum_{M_2 < m_2 \le 2M_2} \sum_{|m_3| \le M_3}
g\bigl(\frac{m_1 u + m_3}{m_2}\bigr)$ is at most the same sum over $|m_3| \le M_3'$. -/
public theorem affineSum_mono_right {g : ℝ → ℝ} (hg : ∀ x, 0 ≤ g x) (M₁ M₂ : ℕ) {M₃ M₃' : ℕ}
    (h : M₃ ≤ M₃') (u : ℝ) : affineSum g M₁ M₂ M₃ u ≤ affineSum g M₁ M₂ M₃' u := by
  unfold affineSum
  refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
    Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hg _
  exact Finset.Icc_subset_Icc (by omega) (by omega)

/-- **Monotonicity of the integral of squared sums.** If $0 \le g \le h$ and $h$ is continuous
and vanishes outside $[-R, R]$ with $R \ge 0$, then the integral of the squared sums of affine
images of $g$ is at most that of $h$, also when the range of $m_3$ grows. -/
public theorem affineIntegral_mono {g h : ℝ → ℝ} (hg : ∀ x, 0 ≤ g x) (hgh : ∀ x, g x ≤ h x)
    (hh : Continuous h) {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ x, R < |x| → h x = 0)
    (M₁ M₂ : ℕ) {M₃ M₃' : ℕ} (hM : M₃ ≤ M₃') :
    affineIntegral g M₁ M₂ M₃ ≤ affineIntegral h M₁ M₂ M₃' := by
  rw [affineIntegral_eq, affineIntegral_eq]
  refine integral_mono_of_nonneg (Eventually.of_forall fun u => sq_nonneg _)
    (integrable_affineSum_sq hh hR0 hR M₁ M₂ M₃') (Eventually.of_forall fun u => ?_)
  have h0 := affineSum_nonneg hg M₁ M₂ M₃ u
  have h1 := (affineSum_mono hgh M₁ M₂ M₃ u).trans
    (affineSum_mono_right (fun x => (hg x).trans (hgh x)) M₁ M₂ hM u)
  exact pow_le_pow_left₀ h0 h1 2

/-- **Change of variables for affine images.** For integers $m_1 \ne 0$, $m_3$ and a natural
number $m_2 \ne 0$, $\int g\bigl(\frac{m_1 u + m_3}{m_2}\bigr) du = \frac{m_2}{|m_1|} \int g$. -/
public theorem integral_comp_affine (g : ℝ → ℝ) {m₁ m₃ : ℤ} {m₂ : ℕ} (hm₁ : m₁ ≠ 0)
    (hm₂ : m₂ ≠ 0) :
    ∫ u, g ((m₁ * u + m₃) / m₂) = (m₂ : ℝ) / |(m₁ : ℝ)| * ∫ x, g x := by
  have h1 : (m₁ : ℝ) ≠ 0 := by exact_mod_cast hm₁
  have h2 : (m₂ : ℝ) ≠ 0 := by exact_mod_cast hm₂
  have e : (fun u : ℝ => g ((m₁ * u + m₃) / m₂)) =
      fun u => (fun y => g (y + m₃ / m₂)) ((m₁ / m₂) * u) := by
    funext u
    congr 1
    field_simp
  rw [e, Measure.integral_comp_mul_left (fun y => g (y + m₃ / m₂)),
    integral_add_right_eq_self (fun y => g y), inv_div, abs_div, smul_eq_mul,
    abs_of_pos (by positivity : (0 : ℝ) < m₂)]

/-- **Integrability of affine images.** If $g$ is integrable, $m_1 \ne 0$, $m_3$ are integers and
$m_2 \ne 0$ is a natural number, then $u \mapsto g\bigl(\frac{m_1 u + m_3}{m_2}\bigr)$ is
integrable. -/
public theorem integrable_comp_affine {g : ℝ → ℝ} (hg : Integrable g) {m₁ m₃ : ℤ} {m₂ : ℕ}
    (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) : Integrable fun u : ℝ => g ((m₁ * u + m₃) / m₂) := by
  have h1 : (m₁ : ℝ) ≠ 0 := by exact_mod_cast hm₁
  have h2 : (m₂ : ℝ) ≠ 0 := by exact_mod_cast hm₂
  have e : (fun u : ℝ => g ((m₁ * u + m₃) / m₂)) =
      fun u => (fun y => g (y + m₃ / m₂)) ((m₁ / m₂) * u) := by
    funext u
    congr 1
    field_simp
  rw [e]
  exact (hg.comp_add_right ((m₃ : ℝ) / m₂)).comp_mul_left' (div_ne_zero h1 h2)

/-- **Trivial bound for sums of affine images.**
Under the hypotheses on $f$, for natural $M \ge 1$ and $M_1, M_2, M_3 \le M$,
$\int \Sigma_f^2 \le 576 M^6 \int f^2$.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(remark after Proposition 9.1)][guth2024largevalues]. -/
public theorem AffineHyp.affineIntegral_le_trivial {c θ T S : ℝ} {A : ℕ → ℝ} {f : ℝ → ℝ}
    (h : AffineHyp c θ A T S f) {M : ℕ} (hM : 1 ≤ M) {M₁ M₂ M₃ : ℕ} (h₁ : M₁ ≤ M)
    (h₂ : M₂ ≤ M) (h₃ : M₃ ≤ M) :
    affineIntegral f M₁ M₂ M₃ ≤ 576 * (M : ℝ) ^ 6 * ∫ u, f u ^ 2 := by
  set I₁ := (Finset.Icc (-(2 * M₁ : ℤ)) (2 * M₁)).filter (fun m => (M₁ : ℤ) < |m|) with hI₁
  set I₂ := Finset.Ioc M₂ (2 * M₂) with hI₂
  set I₃ := Finset.Icc (-(M₃ : ℤ)) M₃ with hI₃
  have hf2 : 0 ≤ ∫ u, f u ^ 2 := MeasureTheory.integral_nonneg fun u => sq_nonneg _
  set N : ℝ := (I₁.card : ℝ) * I₂.card * I₃.card with hN
  have hN0 : 0 ≤ N := by positivity
  have hpt : ∀ u, affineSum f M₁ M₂ M₃ u ^ 2 ≤
      N * ∑ m₁ ∈ I₁, ∑ m₂ ∈ I₂, ∑ m₃ ∈ I₃, f ((m₁ * u + m₃) / m₂) ^ 2 := by
    intro u
    unfold affineSum
    calc (∑ m₁ ∈ I₁, ∑ m₂ ∈ I₂, ∑ m₃ ∈ I₃, f ((m₁ * u + m₃) / m₂)) ^ 2
        ≤ I₁.card * ∑ m₁ ∈ I₁, (∑ m₂ ∈ I₂, ∑ m₃ ∈ I₃, f ((m₁ * u + m₃) / m₂)) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ I₁.card * ∑ m₁ ∈ I₁, (I₂.card *
            ∑ m₂ ∈ I₂, (∑ m₃ ∈ I₃, f ((m₁ * u + m₃) / m₂)) ^ 2) := by
          gcongr
          exact sq_sum_le_card_mul_sum_sq
      _ ≤ I₁.card * ∑ m₁ ∈ I₁, (I₂.card *
            ∑ m₂ ∈ I₂, (I₃.card * ∑ m₃ ∈ I₃, f ((m₁ * u + m₃) / m₂) ^ 2)) := by
          gcongr
          exact sq_sum_le_card_mul_sum_sq
      _ = N * ∑ m₁ ∈ I₁, ∑ m₂ ∈ I₂, ∑ m₃ ∈ I₃, f ((m₁ * u + m₃) / m₂) ^ 2 := by
          simp only [Finset.mul_sum, hN]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by ring
  have hm₁ : ∀ m₁ ∈ I₁, m₁ ≠ 0 ∧ (M₁ : ℝ) + 1 ≤ |(m₁ : ℝ)| := by
    intro m₁ hm
    have := (Finset.mem_filter.mp hm).2
    refine ⟨by rintro rfl; simp at this; omega, ?_⟩
    have : (M₁ : ℤ) + 1 ≤ |m₁| := by omega
    exact_mod_cast this
  have hm₂ : ∀ m₂ ∈ I₂, m₂ ≠ 0 ∧ (m₂ : ℝ) ≤ 2 * M₂ := by
    intro m₂ hm
    rw [Finset.mem_Ioc] at hm
    exact ⟨by omega, by exact_mod_cast hm.2⟩
  have hint3 : ∀ m₁ ∈ I₁, ∀ m₂ ∈ I₂, ∀ m₃ ∈ I₃,
      Integrable fun u : ℝ => f ((m₁ * u + m₃) / m₂) ^ 2 := fun m₁ h1 m₂ h2 m₃ _ =>
    integrable_comp_affine (g := fun x => f x ^ 2) h.integrable_sq (hm₁ m₁ h1).1 (hm₂ m₂ h2).1
  have hratio : ∀ m₁ ∈ I₁, ∀ m₂ ∈ I₂, (m₂ : ℝ) / |(m₁ : ℝ)| ≤ 2 * M₂ / (M₁ + 1) := by
    intro m₁ h1 m₂ h2
    have := (hm₁ m₁ h1).2
    have := (hm₂ m₂ h2).2
    gcongr
  have hc1 : (I₁.card : ℝ) ≤ 4 * (M₁ + 1) := by
    have := card_dyadicShell_le M₁
    linarith
  have hc3 : (I₃.card : ℝ) ≤ 3 * M := by
    rw [hI₃, card_Icc_int_le]
    have : (M₃ : ℝ) ≤ M := by exact_mod_cast h₃
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hc2 : (I₂.card : ℝ) = M₂ := by
    rw [hI₂, Nat.card_Ioc]
    push_cast [show 2 * M₂ - M₂ = M₂ by omega]
    rfl
  rw [affineIntegral_eq]
  calc ∫ u, affineSum f M₁ M₂ M₃ u ^ 2
      ≤ ∫ u, N * ∑ m₁ ∈ I₁, ∑ m₂ ∈ I₂, ∑ m₃ ∈ I₃, f ((m₁ * u + m₃) / m₂) ^ 2 :=
        integral_mono_of_nonneg (Eventually.of_forall fun u => sq_nonneg _)
          ((integrable_finsetSum _ fun m₁ h1 => integrable_finsetSum _ fun m₂ h2 =>
            integrable_finsetSum _ fun m₃ h3 => hint3 m₁ h1 m₂ h2 m₃ h3).const_mul N)
          (Eventually.of_forall hpt)
    _ = N * ∑ m₁ ∈ I₁, ∑ m₂ ∈ I₂, ∑ m₃ ∈ I₃, (m₂ : ℝ) / |(m₁ : ℝ)| * ∫ u, f u ^ 2 := by
        rw [integral_const_mul, integral_finsetSum _ fun m₁ h1 => integrable_finsetSum _
          fun m₂ h2 => integrable_finsetSum _ fun m₃ h3 => hint3 m₁ h1 m₂ h2 m₃ h3]
        refine congrArg _ (Finset.sum_congr rfl fun m₁ h1 => ?_)
        rw [integral_finsetSum _ fun m₂ h2 => integrable_finsetSum _ fun m₃ h3 =>
          hint3 m₁ h1 m₂ h2 m₃ h3]
        refine Finset.sum_congr rfl fun m₂ h2 => ?_
        rw [integral_finsetSum _ fun m₃ h3 => hint3 m₁ h1 m₂ h2 m₃ h3]
        refine Finset.sum_congr rfl fun m₃ _ => ?_
        exact integral_comp_affine (fun x => f x ^ 2) (hm₁ m₁ h1).1 (hm₂ m₂ h2).1
    _ ≤ N * ∑ m₁ ∈ I₁, ∑ m₂ ∈ I₂, ∑ m₃ ∈ I₃, 2 * (M₂ : ℝ) / (M₁ + 1) * ∫ u, f u ^ 2 := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m₁ h1 => Finset.sum_le_sum
          fun m₂ h2 => Finset.sum_le_sum fun m₃ _ =>
            mul_le_mul_of_nonneg_right (hratio m₁ h1 m₂ h2) hf2) hN0
    _ = N * (N * (2 * (M₂ : ℝ) / (M₁ + 1) * ∫ u, f u ^ 2)) := by
        simp only [Finset.sum_const, nsmul_eq_mul, hN]
        ring
    _ ≤ 576 * (M : ℝ) ^ 6 * ∫ u, f u ^ 2 := by
        have hM1 : (M₁ : ℝ) + 1 ≤ 2 * M := by
          have : (M₁ : ℝ) ≤ M := by exact_mod_cast h₁
          have : (1 : ℝ) ≤ M := by exact_mod_cast hM
          linarith
        have hM2 : (M₂ : ℝ) ≤ M := by exact_mod_cast h₂
        have hpos : (0 : ℝ) < M₁ + 1 := by positivity
        have key : N * (N * (2 * (M₂ : ℝ) / (M₁ + 1))) ≤ 576 * (M : ℝ) ^ 6 := by
          have e : N * (N * (2 * (M₂ : ℝ) / (M₁ + 1))) =
              2 * ((I₁.card : ℝ) ^ 2 / (M₁ + 1)) * M₂ ^ 3 * (I₃.card : ℝ) ^ 2 := by
            rw [hN, hc2]
            field_simp
          rw [e]
          have h1 : (I₁.card : ℝ) ^ 2 / (M₁ + 1) ≤ 16 * (M₁ + 1) := by
            rw [div_le_iff₀ hpos]
            nlinarith [sq_nonneg ((I₁.card : ℝ)), Nat.cast_nonneg (α := ℝ) I₁.card]
          have h3 : (I₃.card : ℝ) ^ 2 ≤ 9 * (M : ℝ) ^ 2 := by
            nlinarith [Nat.cast_nonneg (α := ℝ) I₃.card]
          have hM2' : (M₂ : ℝ) ^ 3 ≤ (M : ℝ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hM2 3
          calc 2 * ((I₁.card : ℝ) ^ 2 / (M₁ + 1)) * M₂ ^ 3 * (I₃.card : ℝ) ^ 2
              ≤ 2 * (16 * (2 * M)) * M ^ 3 * (9 * M ^ 2) := by
                gcongr
                exact h1.trans (by linarith)
            _ = 576 * (M : ℝ) ^ 6 := by ring
        calc N * (N * (2 * (M₂ : ℝ) / (M₁ + 1) * ∫ u, f u ^ 2))
            = N * (N * (2 * (M₂ : ℝ) / (M₁ + 1))) * ∫ u, f u ^ 2 := by ring
          _ ≤ 576 * (M : ℝ) ^ 6 * ∫ u, f u ^ 2 := mul_le_mul_of_nonneg_right key hf2

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
