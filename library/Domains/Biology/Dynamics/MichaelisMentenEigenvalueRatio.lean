/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.MichaelisMenten
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Eigenvalue-ratio criterion against quasi-steady-state reduction

For the irreversible Michaelis–Menten mechanism $E + S \rightleftharpoons C \to E + P$ with rate
constants $k_1, k_{-1}, k_2$ and total enzyme $e_0$, the free enzyme is $e = e_0 - c$, and the
substrate $s$ and the complex $c$ follow the reduced $(s, c)$ system, built from the mass-action
rates of `MathlibExt.Biology.Dynamics.MichaelisMenten`. Its stationary point $(0, 0)$ has
Jacobian $J$ with characteristic polynomial $\tau^2 + \sigma_1 \tau + \sigma_2$, where
$\sigma_1 = k_{-1} + k_2 + k_1 e_0$ and $\sigma_2 = k_1 k_2 e_0$.

* `Domains.Biology.Dynamics.MichaelisMentenEigenvalueRatio.hasFDerivAt_totalEnzymeField`: for
  all real parameters, the reduced field vanishes at $(0, 0)$ with derivative given by the matrix
  $J$ with rows $(-k_1 e_0, k_{-1})$ and $(k_1 e_0, -(k_{-1} + k_2))$.
* `Domains.Biology.Dynamics.MichaelisMentenEigenvalueRatio.jacobian_charpoly`: for
  $k_1, k_2, e_0 > 0$ and $k_{-1} \ge 0$, the characteristic polynomial of $J$ is
  $\tau^2 + \sigma_1 \tau + \sigma_2$, and the eigenvalues of $J$ are $-\lambda_1, -\lambda_2$
  with $0 < \lambda_1 \le \lambda_2$.
* `Domains.Biology.Dynamics.MichaelisMentenEigenvalueRatio.ratio_ge_iff`: for $0 < \delta \le 1$
  and a real $2 \times 2$ matrix with real eigenvalues $\mu_1, \mu_2$ of equal sign and
  $\lvert \mu_1 \rvert \le \lvert \mu_2 \rvert$, $\mu_1 / \mu_2 \ge \delta$ if and only if
  $\sigma_2 / (\sigma_1^2 - 2 \sigma_2) \ge \delta / (1 + \delta^2)$, where
  $\tau^2 + \sigma_1 \tau + \sigma_2$ is its characteristic polynomial.
* `Domains.Biology.Dynamics.MichaelisMentenEigenvalueRatio.ratio_iff_rates`: for
  $k_1, k_2, e_0 > 0$, $k_{-1} \ge 0$ and $0 < \delta \le 1$, the condition
  $\lambda_1 / \lambda_2 \ge \delta$ and the reverse condition $\lambda_1 / \lambda_2 \le \delta$
  are each equivalent to a polynomial inequality in the rate constants.
* `Domains.Biology.Dynamics.MichaelisMentenEigenvalueRatio.eigenvalues_eq_iff`: for
  $k_1, k_2, e_0 > 0$ and $k_{-1} \ge 0$, $\lambda_1 = \lambda_2$ if and only if $k_1 e_0 = k_2$
  and $k_{-1} = 0$.
* `Domains.Biology.Dynamics.MichaelisMentenEigenvalueRatio.ratio_bounds`: for
  $k_1, k_2, e_0 > 0$ and $k_{-1} \ge 0$, with $K_M = (k_{-1} + k_2) / k_1$, $K = k_2 / k_1$ and
  $q = K e_0 / (K_M + e_0)^2$, the ratio satisfies $q \le \lambda_1 / \lambda_2 \le 4 q$.
-/

public section

open Polynomial MathlibExt.Biology.Dynamics.MichaelisMenten

namespace Domains.Biology.Dynamics.MichaelisMentenEigenvalueRatio

/-- **Reduced Michaelis–Menten system.** For the irreversible Michaelis–Menten mechanism
$E + S \rightleftharpoons C \to E + P$ with rate constants $k_1, k_{-1}, k_2$ and total enzyme
$e_0$, the free enzyme is $e = e_0 - c$, and the substrate $s$ and the complex $c$ evolve by the
field $f$ on states $(s, c) \in \mathbb R^2$ given by

$$f(s, c) = \bigl(-k_1 (e_0 - c) s + k_{-1} c,\ k_1 (e_0 - c) s - (k_{-1} + k_2) c\bigr).$$

The definition takes any real parameters.

Source: as defined on the repository page [Eigenvalue-ratio criterion against quasi-steady-state reduction](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/eigenvalue-ratio-criterion-against-quasi-steady-state-reduction.md),
which credits [Justin Eilertsen, Santiago Schnell and Sebastian Walcher, *On the
anti-quasi-steady-state conditions of enzyme kinetics* (Preprint version: arXiv:2112.04098 (2021),
Lemma 1, Proposition 1 and Remark 2 (Section 3))][eilertsen2021anti] (not read; unverified). -/
def totalEnzymeField (k₁ kb k₂ e₀ : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![substrateRate k₁ kb (x 0) (x 1) (e₀ - x 1), complexRate k₁ kb k₂ (x 0) (x 1) (e₀ - x 1)]

theorem totalEnzymeField_apply_zero (k₁ kb k₂ e₀ : ℝ) (x : Fin 2 → ℝ) :
    totalEnzymeField k₁ kb k₂ e₀ x 0 = -k₁ * (e₀ - x 1) * x 0 + kb * x 1 := by
  simp [totalEnzymeField, substrateRate]

theorem totalEnzymeField_apply_one (k₁ kb k₂ e₀ : ℝ) (x : Fin 2 → ℝ) :
    totalEnzymeField k₁ kb k₂ e₀ x 1 = k₁ * (e₀ - x 1) * x 0 - (kb + k₂) * x 1 := by
  simp [totalEnzymeField, complexRate]

/-- **The Jacobian at the stationary point.** For any real rate constants $k_1, k_{-1}, k_2$ and
total enzyme $e_0$, the field $f$ of the reduced Michaelis–Menten system vanishes at $(0, 0)$, and
its derivative there is the linear map with matrix

$$J = \begin{pmatrix} -k_1 e_0 & k_{-1} \\ k_1 e_0 & -(k_{-1} + k_2) \end{pmatrix}.$$

Source: Derived here from the repository page [Eigenvalue-ratio criterion against quasi-steady-state reduction](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/eigenvalue-ratio-criterion-against-quasi-steady-state-reduction.md),
which credits [Justin Eilertsen, Santiago Schnell and Sebastian Walcher, *On the
anti-quasi-steady-state conditions of enzyme kinetics* (Preprint version: arXiv:2112.04098 (2021),
Lemma 1, Proposition 1 and Remark 2 (Section 3))][eilertsen2021anti] (not read; unverified). -/
theorem hasFDerivAt_totalEnzymeField (k₁ kb k₂ e₀ : ℝ) :
    totalEnzymeField k₁ kb k₂ e₀ 0 = 0 ∧
      HasFDerivAt (totalEnzymeField k₁ kb k₂ e₀)
        (LinearMap.toContinuousLinearMap
          (Matrix.toLin' !![-(k₁ * e₀), kb; k₁ * e₀, -(kb + k₂)])) 0 := by
  refine ⟨?_, ?_⟩
  · funext i
    fin_cases i <;> simp [totalEnzymeField, substrateRate, complexRate]
  · have h0 : HasFDerivAt (fun x : Fin 2 → ℝ => x 0) (ContinuousLinearMap.proj 0)
        (0 : Fin 2 → ℝ) := hasFDerivAt_apply (𝕜 := ℝ) 0 0
    have h1 : HasFDerivAt (fun x : Fin 2 → ℝ => x 1) (ContinuousLinearMap.proj 1)
        (0 : Fin 2 → ℝ) := hasFDerivAt_apply (𝕜 := ℝ) 1 0
    rw [hasFDerivAt_pi']
    intro i
    fin_cases i
    · have h := (((h1.const_sub e₀).mul h0).const_mul (-k₁)).add (h1.const_mul kb)
      convert h using 1
      · funext x
        simp only [Fin.zero_eta, totalEnzymeField_apply_zero, Pi.add_apply, Pi.mul_apply]
        ring
      · ext v
        simp [Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
        ring
    · have h := (((h1.const_sub e₀).mul h0).const_mul k₁).sub (h1.const_mul (kb + k₂))
      convert h using 1
      · funext x
        simp only [Fin.mk_one, totalEnzymeField_apply_one, Pi.sub_apply, Pi.mul_apply]
        ring
      · ext v
        simp [Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
        ring

-- Trace and determinant of a `2 × 2` matrix from a factorization of its characteristic polynomial.
private theorem trace_det_of_charpoly {A : Matrix (Fin 2) (Fin 2) ℝ} {μ₁ μ₂ : ℝ}
    (h : A.charpoly = (X - C μ₁) * (X - C μ₂)) : A.trace = μ₁ + μ₂ ∧ A.det = μ₁ * μ₂ := by
  rw [Matrix.charpoly_fin_two, show (X - C μ₁) * (X - C μ₂) =
      X ^ 2 - C (μ₁ + μ₂) * X + C (μ₁ * μ₂) by simp only [map_add, map_mul]; ring] at h
  have h1 := congrArg (fun p : ℝ[X] => p.coeff 1) h
  have h0 := congrArg (fun p : ℝ[X] => p.coeff 0) h
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X, coeff_C] at h0 h1
  norm_num at h0 h1
  exact ⟨by linarith, by linarith⟩

/-- **The eigenvalues at the stationary point.** For rate constants $k_1, k_2 > 0$,
$k_{-1} \ge 0$ and total enzyme $e_0 > 0$, the Jacobian $J$ of the reduced Michaelis–Menten
system at $(0, 0)$ has characteristic polynomial $\tau^2 + \sigma_1 \tau + \sigma_2$ with

$$\sigma_1 = k_{-1} + k_2 + k_1 e_0, \qquad \sigma_2 = k_1 k_2 e_0,$$

and real negative eigenvalues $-\lambda_1, -\lambda_2$ with $0 < \lambda_1 \le \lambda_2$: the
characteristic polynomial is $(\tau + \lambda_1)(\tau + \lambda_2)$.

Source: as stated on the repository page [Eigenvalue-ratio criterion against quasi-steady-state reduction](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/eigenvalue-ratio-criterion-against-quasi-steady-state-reduction.md),
which leaves the signs of the rate constants and of $e_0$ implicit (read here as
$k_1, k_2, e_0 > 0$ and $k_{-1} \ge 0$, its case $k_{-1} = 0$ included), and credits [Justin
Eilertsen, Santiago Schnell and Sebastian Walcher, *On the anti-quasi-steady-state conditions of
enzyme kinetics* (Preprint version: arXiv:2112.04098 (2021), Lemma 1, Proposition 1 and Remark 2
(Section 3))][eilertsen2021anti] (not read; unverified). -/
theorem jacobian_charpoly {k₁ kb k₂ e₀ : ℝ} (hk₁ : 0 < k₁) (hkb : 0 ≤ kb) (hk₂ : 0 < k₂)
    (he₀ : 0 < e₀) :
    (LinearMap.toMatrix'
        (fderiv ℝ (totalEnzymeField k₁ kb k₂ e₀) 0 : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ)).charpoly =
      X ^ 2 + C (kb + k₂ + k₁ * e₀) * X + C (k₁ * k₂ * e₀) ∧
    ∃ l₁ l₂ : ℝ, 0 < l₁ ∧ l₁ ≤ l₂ ∧
      (LinearMap.toMatrix'
        (fderiv ℝ (totalEnzymeField k₁ kb k₂ e₀) 0 : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ)).charpoly =
        (X + C l₁) * (X + C l₂) := by
  have hc : (LinearMap.toMatrix'
      (fderiv ℝ (totalEnzymeField k₁ kb k₂ e₀) 0 : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ)).charpoly =
      X ^ 2 + C (kb + k₂ + k₁ * e₀) * X + C (k₁ * k₂ * e₀) := by
    rw [(hasFDerivAt_totalEnzymeField k₁ kb k₂ e₀).2.fderiv, LinearMap.coe_toContinuousLinearMap,
      LinearMap.toMatrix'_toLin', Matrix.charpoly_fin_two, Matrix.trace_fin_two_of,
      Matrix.det_fin_two_of]
    simp only [map_add, map_neg, map_mul, map_sub]
    ring
  refine ⟨hc, ?_⟩
  -- the discriminant is `(k₁ e₀ - k₂)² + k₋₁² + 2 k₋₁ (k₁ e₀ + k₂) ≥ 0`
  have hD : 0 ≤ (kb + k₂ + k₁ * e₀) ^ 2 - 4 * (k₁ * k₂ * e₀) := by
    nlinarith [sq_nonneg (k₁ * e₀ - k₂), sq_nonneg kb,
      mul_nonneg hkb (by positivity : (0 : ℝ) ≤ k₁ * e₀ + k₂)]
  have hσ₁ : 0 < kb + k₂ + k₁ * e₀ := by positivity
  have hσ₂ : 0 < k₁ * k₂ * e₀ := by positivity
  set s := Real.sqrt ((kb + k₂ + k₁ * e₀) ^ 2 - 4 * (k₁ * k₂ * e₀)) with hs
  have hs2 : s ^ 2 = (kb + k₂ + k₁ * e₀) ^ 2 - 4 * (k₁ * k₂ * e₀) := Real.sq_sqrt hD
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsl : s < kb + k₂ + k₁ * e₀ := by
    rw [hs, Real.sqrt_lt' hσ₁]
    linarith
  refine ⟨(kb + k₂ + k₁ * e₀ - s) / 2, (kb + k₂ + k₁ * e₀ + s) / 2, by linarith, by linarith, ?_⟩
  rw [hc]
  have e : (X + C ((kb + k₂ + k₁ * e₀ - s) / 2)) * (X + C ((kb + k₂ + k₁ * e₀ + s) / 2)) =
      X ^ 2 + C ((kb + k₂ + k₁ * e₀ - s) / 2 + (kb + k₂ + k₁ * e₀ + s) / 2) * X +
        C ((kb + k₂ + k₁ * e₀ - s) / 2 * ((kb + k₂ + k₁ * e₀ + s) / 2)) := by
    simp only [map_add, map_mul]
    ring
  rw [e, show (kb + k₂ + k₁ * e₀ - s) / 2 + (kb + k₂ + k₁ * e₀ + s) / 2 = kb + k₂ + k₁ * e₀ by
    ring, show (kb + k₂ + k₁ * e₀ - s) / 2 * ((kb + k₂ + k₁ * e₀ + s) / 2) = k₁ * k₂ * e₀ by
    linear_combination (-1 / 4 : ℝ) * hs2]

-- `t ↦ t / (1 + t²)` is strictly increasing on `(0, 1]`, compared in both directions.
private theorem key {r δ : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (δ ≤ r ↔ δ / (1 + δ ^ 2) ≤ r / (1 + r ^ 2)) ∧
      (r ≤ δ ↔ r / (1 + r ^ 2) ≤ δ / (1 + δ ^ 2)) := by
  have h1 : (0 : ℝ) < 1 + δ ^ 2 := by positivity
  have h2 : (0 : ℝ) < 1 + r ^ 2 := by positivity
  rw [div_le_div_iff₀ h1 h2, div_le_div_iff₀ h2 h1]
  -- `r (1 + δ²) - δ (1 + r²) = (r - δ)(1 - r δ)`
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · nlinarith [mul_nonneg (sub_nonneg.2 h)
      (by nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - r by linarith) hδ.le] : (0 : ℝ) ≤ 1 - r * δ)]
  · by_contra hc
    have hc := not_le.1 hc
    nlinarith [mul_pos (sub_pos.2 hc)
      (by nlinarith [mul_pos (show (0 : ℝ) < 1 - r by linarith) hδ] : (0 : ℝ) < 1 - r * δ)]
  · nlinarith [mul_nonneg (sub_nonneg.2 h)
      (by nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - δ by linarith) hr.le] : (0 : ℝ) ≤ 1 - r * δ)]
  · by_contra hc
    have hc := not_le.1 hc
    nlinarith [mul_pos (sub_pos.2 hc)
      (by nlinarith [mul_pos (show (0 : ℝ) < 1 - δ by linarith) hr] : (0 : ℝ) < 1 - r * δ)]

/-- **Eigenvalue ratio through trace and determinant.** Let $A$ be a real $2 \times 2$ matrix
with characteristic polynomial $\tau^2 + \sigma_1 \tau + \sigma_2$, so
$\sigma_1 = -\operatorname{tr} A$ and $\sigma_2 = \det A$, whose eigenvalues $\mu_1, \mu_2$ are real
and of equal sign, that is, the characteristic polynomial is $(\tau - \mu_1)(\tau - \mu_2)$ with
$\mu_1 \mu_2 > 0$, labelled so that $\lvert \mu_1 \rvert \le \lvert \mu_2 \rvert$. For
$0 < \delta \le 1$,

$$\frac{\mu_1}{\mu_2} \ge \delta \iff \frac{\sigma_2}{\sigma_1^2 - 2\sigma_2} \ge
\frac{\delta}{1 + \delta^2}.$$

Source: as stated on the repository page [Eigenvalue-ratio criterion against quasi-steady-state reduction](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/eigenvalue-ratio-criterion-against-quasi-steady-state-reduction.md),
which credits [Justin Eilertsen, Santiago Schnell and Sebastian Walcher, *On the
anti-quasi-steady-state conditions of enzyme kinetics* (Preprint version: arXiv:2112.04098 (2021),
Lemma 1, Proposition 1 and Remark 2 (Section 3))][eilertsen2021anti] (not read; unverified). -/
theorem ratio_ge_iff {A : Matrix (Fin 2) (Fin 2) ℝ} {μ₁ μ₂ δ : ℝ}
    (hA : A.charpoly = (X - C μ₁) * (X - C μ₂)) (hpos : 0 < μ₁ * μ₂) (hle : |μ₁| ≤ |μ₂|)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    δ ≤ μ₁ / μ₂ ↔ δ / (1 + δ ^ 2) ≤ A.det / ((-A.trace) ^ 2 - 2 * A.det) := by
  obtain ⟨htr, hdet⟩ := trace_det_of_charpoly hA
  have hμ₂ : μ₂ ≠ 0 := by
    rintro rfl
    simp at hpos
  have hr : 0 < μ₁ / μ₂ := by
    have e : μ₁ / μ₂ = μ₁ * μ₂ / μ₂ ^ 2 := by field_simp
    rw [e]
    positivity
  have hr1 : μ₁ / μ₂ ≤ 1 := by
    rw [← abs_of_pos hr, abs_div]
    exact div_le_one_of_le₀ hle (abs_nonneg _)
  -- `λ₁/λ₂ + λ₂/λ₁ = (σ₁² - 2σ₂)/σ₂`, and `t ↦ t + 1/t` decreases on `(0, 1]`
  have e : A.det / ((-A.trace) ^ 2 - 2 * A.det) = μ₁ / μ₂ / (1 + (μ₁ / μ₂) ^ 2) := by
    rw [htr, hdet, show (-(μ₁ + μ₂)) ^ 2 - 2 * (μ₁ * μ₂) = μ₁ ^ 2 + μ₂ ^ 2 by ring]
    have : μ₁ ^ 2 + μ₂ ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  rw [e]
  exact (key hr hr1 hδ hδ1).1

-- Sum and product of the eigenvalue magnitudes at the stationary point.
private theorem sum_prod_of_jacobian {k₁ kb k₂ e₀ l₁ l₂ : ℝ}
    (hJ : (LinearMap.toMatrix'
      (fderiv ℝ (totalEnzymeField k₁ kb k₂ e₀) 0 : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ)).charpoly =
        (X + C l₁) * (X + C l₂)) :
    l₁ + l₂ = kb + k₂ + k₁ * e₀ ∧ l₁ * l₂ = k₁ * k₂ * e₀ := by
  rw [(hasFDerivAt_totalEnzymeField k₁ kb k₂ e₀).2.fderiv, LinearMap.coe_toContinuousLinearMap,
    LinearMap.toMatrix'_toLin'] at hJ
  have h := trace_det_of_charpoly (μ₁ := -l₁) (μ₂ := -l₂) (by
    rw [hJ]
    simp only [map_neg, sub_neg_eq_add])
  rw [Matrix.trace_fin_two_of, Matrix.det_fin_two_of] at h
  exact ⟨by linear_combination h.1, by linear_combination -h.2⟩

-- Both eigenvalue magnitudes are positive.
private theorem pos_of_jacobian {k₁ kb k₂ e₀ l₁ l₂ : ℝ} (hk₁ : 0 < k₁) (hkb : 0 ≤ kb)
    (hk₂ : 0 < k₂) (he₀ : 0 < e₀)
    (hJ : (LinearMap.toMatrix'
      (fderiv ℝ (totalEnzymeField k₁ kb k₂ e₀) 0 : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ)).charpoly =
        (X + C l₁) * (X + C l₂)) :
    0 < l₁ ∧ 0 < l₂ := by
  obtain ⟨hs, hp⟩ := sum_prod_of_jacobian hJ
  have hσ₁ : 0 < l₁ + l₂ := by rw [hs]; positivity
  have hσ₂ : 0 < l₁ * l₂ := by rw [hp]; positivity
  have h₁ : 0 < l₁ := by
    by_contra h
    have h := not_lt.1 h
    nlinarith [mul_nonneg (neg_nonneg.2 h) (show (0 : ℝ) ≤ l₂ by linarith)]
  exact ⟨h₁, by nlinarith⟩

/-- **Local anti-quasi-steady-state condition.** For rate constants $k_1, k_2 > 0$,
$k_{-1} \ge 0$, total enzyme $e_0 > 0$ and $0 < \delta \le 1$, let $-\lambda_1, -\lambda_2$ with
$\lambda_1 \le \lambda_2$ be the eigenvalues of the Jacobian $J$ of the reduced Michaelis–Menten
system at $(0, 0)$, that is, the characteristic polynomial of $J$ is
$(\tau + \lambda_1)(\tau + \lambda_2)$. Then

$$\frac{\lambda_1}{\lambda_2} \ge \delta \iff k_1 k_2 e_0 \ge \frac{\delta}{1 + \delta^2}
\Big((k_{-1} + k_2 + k_1 e_0)^2 - 2 k_1 k_2 e_0\Big),$$

and the reverse inequalities are equivalent as well: $\lambda_1 / \lambda_2 \le \delta$ if and
only if $k_1 k_2 e_0 \le \frac{\delta}{1 + \delta^2}
\big((k_{-1} + k_2 + k_1 e_0)^2 - 2 k_1 k_2 e_0\big)$.

Source: as stated on the repository page [Eigenvalue-ratio criterion against quasi-steady-state reduction](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/eigenvalue-ratio-criterion-against-quasi-steady-state-reduction.md),
which leaves the signs of the rate constants and of $e_0$ implicit (read here as
$k_1, k_2, e_0 > 0$ and $k_{-1} \ge 0$, its case $k_{-1} = 0$ included), and credits [Justin
Eilertsen, Santiago Schnell and Sebastian Walcher, *On the anti-quasi-steady-state conditions of
enzyme kinetics* (Preprint version: arXiv:2112.04098 (2021), Lemma 1, Proposition 1 and Remark 2
(Section 3))][eilertsen2021anti] (not read; unverified). -/
theorem ratio_iff_rates {k₁ kb k₂ e₀ δ l₁ l₂ : ℝ} (hk₁ : 0 < k₁) (hkb : 0 ≤ kb) (hk₂ : 0 < k₂)
    (he₀ : 0 < e₀) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hl : l₁ ≤ l₂)
    (hJ : (LinearMap.toMatrix'
      (fderiv ℝ (totalEnzymeField k₁ kb k₂ e₀) 0 : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ)).charpoly =
        (X + C l₁) * (X + C l₂)) :
    (δ ≤ l₁ / l₂ ↔ δ / (1 + δ ^ 2) * ((kb + k₂ + k₁ * e₀) ^ 2 - 2 * (k₁ * k₂ * e₀)) ≤
        k₁ * k₂ * e₀) ∧
      (l₁ / l₂ ≤ δ ↔ k₁ * k₂ * e₀ ≤
        δ / (1 + δ ^ 2) * ((kb + k₂ + k₁ * e₀) ^ 2 - 2 * (k₁ * k₂ * e₀))) := by
  obtain ⟨hs, hp⟩ := sum_prod_of_jacobian hJ
  obtain ⟨hl₁, hl₂⟩ := pos_of_jacobian hk₁ hkb hk₂ he₀ hJ
  have hσ : (kb + k₂ + k₁ * e₀) ^ 2 - 2 * (k₁ * k₂ * e₀) = l₁ ^ 2 + l₂ ^ 2 := by
    rw [← hs, ← hp]
    ring
  rw [hσ, ← hp]
  have hq : 0 < l₁ ^ 2 + l₂ ^ 2 := by positivity
  have e : l₁ * l₂ / (l₁ ^ 2 + l₂ ^ 2) = l₁ / l₂ / (1 + (l₁ / l₂) ^ 2) := by
    field_simp
    ring
  rw [← le_div_iff₀ hq, ← div_le_iff₀ hq, e]
  exact key (div_pos hl₁ hl₂) (div_le_one_of_le₀ hl hl₂.le) hδ hδ1

/-- **Equal eigenvalues.** For rate constants $k_1, k_2 > 0$, $k_{-1} \ge 0$ and total enzyme
$e_0 > 0$, let $-\lambda_1, -\lambda_2$ be the eigenvalues of the Jacobian $J$ of the reduced
Michaelis–Menten system at $(0, 0)$, that is, the characteristic polynomial of $J$ is
$(\tau + \lambda_1)(\tau + \lambda_2)$. The ratio $\lambda_1 / \lambda_2$ is maximal,
$\lambda_1 = \lambda_2$, if and only if $k_1 e_0 = k_2$ and $k_{-1} = 0$.

Source: as stated on the repository page [Eigenvalue-ratio criterion against quasi-steady-state reduction](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/eigenvalue-ratio-criterion-against-quasi-steady-state-reduction.md),
which leaves the signs of the rate constants and of $e_0$ implicit (read here as
$k_1, k_2, e_0 > 0$ and $k_{-1} \ge 0$, its case $k_{-1} = 0$ included), and credits [Justin
Eilertsen, Santiago Schnell and Sebastian Walcher, *On the anti-quasi-steady-state conditions of
enzyme kinetics* (Preprint version: arXiv:2112.04098 (2021), Lemma 1, Proposition 1 and Remark 2
(Section 3))][eilertsen2021anti] (not read; unverified). -/
theorem eigenvalues_eq_iff {k₁ kb k₂ e₀ l₁ l₂ : ℝ} (hk₁ : 0 < k₁) (hkb : 0 ≤ kb)
    (hk₂ : 0 < k₂) (he₀ : 0 < e₀)
    (hJ : (LinearMap.toMatrix'
      (fderiv ℝ (totalEnzymeField k₁ kb k₂ e₀) 0 : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ)).charpoly =
        (X + C l₁) * (X + C l₂)) :
    l₁ = l₂ ↔ k₁ * e₀ = k₂ ∧ kb = 0 := by
  obtain ⟨hs, hp⟩ := sum_prod_of_jacobian hJ
  -- the discriminant `(λ₁ - λ₂)²` as a sum of nonnegative terms
  have hd : (l₁ - l₂) ^ 2 = (k₁ * e₀ - k₂) ^ 2 + kb ^ 2 + 2 * kb * (k₁ * e₀ + k₂) := by
    rw [show (l₁ - l₂) ^ 2 = (l₁ + l₂) ^ 2 - 4 * (l₁ * l₂) by ring, hs, hp]
    ring
  have h3 : 0 ≤ 2 * kb * (k₁ * e₀ + k₂) := by positivity
  constructor
  · intro h
    rw [h, sub_self] at hd
    have hk : (k₁ * e₀ - k₂) ^ 2 = 0 := by nlinarith [sq_nonneg (k₁ * e₀ - k₂), sq_nonneg kb]
    have hb : kb ^ 2 = 0 := by nlinarith [sq_nonneg (k₁ * e₀ - k₂), sq_nonneg kb]
    exact ⟨sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hk), pow_eq_zero_iff two_ne_zero |>.1 hb⟩
  · rintro ⟨h1, h2⟩
    have : (l₁ - l₂) ^ 2 = 0 := by
      rw [hd, h1, h2]
      ring
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

/-- **Two-sided comparison with $K e_0 / (K_M + e_0)^2$.** For rate constants $k_1, k_2 > 0$,
$k_{-1} \ge 0$ and total enzyme $e_0 > 0$, let $-\lambda_1, -\lambda_2$ with
$\lambda_1 \le \lambda_2$ be the eigenvalues of the Jacobian of the reduced Michaelis–Menten
system at $(0, 0)$, let $K_M = (k_{-1} + k_2) / k_1$ be the Michaelis constant, $K = k_2 / k_1$,
and $q = K e_0 / (K_M + e_0)^2$. Then

$$q \le \frac{\lambda_1}{\lambda_2} \le 4 q,$$

so $\lambda_1 / \lambda_2$ is small exactly when $q$ is small, an exact form of the informal
equivalence of $\lambda_1 / \lambda_2 \ll 1$ and $K e_0 / (K_M + e_0)^2 \ll 1$.

Source: Derived here from the repository page [Eigenvalue-ratio criterion against quasi-steady-state reduction](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/eigenvalue-ratio-criterion-against-quasi-steady-state-reduction.md),
which leaves the signs of the rate constants and of $e_0$ implicit (read here as
$k_1, k_2, e_0 > 0$ and $k_{-1} \ge 0$, its case $k_{-1} = 0$ included), and credits [Justin
Eilertsen, Santiago Schnell and Sebastian Walcher, *On the anti-quasi-steady-state conditions of
enzyme kinetics* (Preprint version: arXiv:2112.04098 (2021), Lemma 1, Proposition 1 and Remark 2
(Section 3))][eilertsen2021anti] (not read; unverified). -/
theorem ratio_bounds {k₁ kb k₂ e₀ l₁ l₂ : ℝ} (hk₁ : 0 < k₁) (hkb : 0 ≤ kb) (hk₂ : 0 < k₂)
    (he₀ : 0 < e₀) (hl : l₁ ≤ l₂)
    (hJ : (LinearMap.toMatrix'
      (fderiv ℝ (totalEnzymeField k₁ kb k₂ e₀) 0 : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ)).charpoly =
        (X + C l₁) * (X + C l₂)) :
    k₂ / k₁ * e₀ / (michaelisConstant k₁ kb k₂ + e₀) ^ 2 ≤ l₁ / l₂ ∧
      l₁ / l₂ ≤ 4 * (k₂ / k₁ * e₀ / (michaelisConstant k₁ kb k₂ + e₀) ^ 2) := by
  obtain ⟨hs, hp⟩ := sum_prod_of_jacobian hJ
  obtain ⟨hl₁, hl₂⟩ := pos_of_jacobian hk₁ hkb hk₂ he₀ hJ
  -- `q = σ₂ / σ₁²` and `λ₁ λ₂ / (λ₁ + λ₂)² = r / (1 + r)²` with `r = λ₁ / λ₂ ∈ (0, 1]`
  have hq : k₂ / k₁ * e₀ / (michaelisConstant k₁ kb k₂ + e₀) ^ 2 = l₁ * l₂ / (l₁ + l₂) ^ 2 := by
    have hσ₁ : kb + k₂ + k₁ * e₀ ≠ 0 := by positivity
    rw [hs, hp, michaelisConstant,
      show (kb + k₂) / k₁ + e₀ = (kb + k₂ + k₁ * e₀) / k₁ by field_simp]
    field_simp
  rw [hq]
  constructor
  · rw [div_le_div_iff₀ (by positivity) hl₂]
    nlinarith [mul_pos (mul_pos hl₁ hl₁) (by linarith : (0 : ℝ) < l₁ + 2 * l₂)]
  · rw [← mul_div_assoc, div_le_div_iff₀ hl₂ (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hl₁.le (sub_nonneg.2 hl))
      (by linarith : (0 : ℝ) ≤ l₁ + 3 * l₂)]

end Domains.Biology.Dynamics.MichaelisMentenEigenvalueRatio
