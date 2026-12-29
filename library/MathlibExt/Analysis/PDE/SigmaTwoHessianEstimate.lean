/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Hessian estimates for the sigma-2 equation in dimension four

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4): taken from
leanprover/lean-eval at commit 38361be884302c7edce1908c4aef8296eb2cb27e, module
`LeanEval.Analysis.HessianEstimates` — annals_hessian_estimates (manifest
`manifests/problems/annals_hessian_estimates.toml`, rev 1, submitter David
Ledvinka, status active) — distributed under the Apache License, Version 2.0.
lean-eval ships no `NOTICE` file. Changes made: converted each
`@[eval_problem]` theorem into a Batteries `theorem_wanted` (data/instance
holes into `def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules, and placed
the declarations in the `MathlibExt.Analysis.HessianEstimatesWanted` namespace.
Mathematical statements are unchanged. Source: R. Shankar and Y. Yuan, `Hessian
estimates for the sigma-2 equation in dimension four`, Annals of Math, 201 (2)
2025. Statement taken from AnnalsChallenge (v1.0.0, e32eb14),
AnnalsChallenge/AnnalsOfMathematics/2025-201-2-HessianEstimates.lean

The declarations were subsequently moved to this module, which proves `theorem_1_1`.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import MathlibExt.Analysis.PDE.SigmaTwoHessianEstimate.LaplacianBound
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Integral.IntegrableOn

@[expose] public section

namespace MathlibExt.Analysis.HessianEstimatesWanted
/-!
# Main Statement from Hessian estimates for the sigma-2 equation in dimension four

We formalise the statement of the main result from R. Shankar and Y. Yuan,
`Hessian estimates for the sigma-2 equation in dimension four`, Annals of Math, 201 (2) 2025.
-/

set_option autoImplicit false

namespace HessianEstimates

open Laplacian Metric ContDiff MeasureTheory ENNReal

section Definitions

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- **C¹ norm on a set.** Let $E$ and $F$ be real normed spaces and let $\mu$ be a measure on $E$
(by default the volume measure). For a function $f : E \to F$ and a set $s \subseteq E$, write
$\mu_s$ for the restriction of $\mu$ to $s$. The $C^1$ norm of $f$ on $s$ is the extended
nonnegative real number
$$\|f\|_{C^1(s)} = \|f\|_{L^\infty(\mu_s)} + \|Df\|_{L^\infty(\mu_s)},$$
where $\|g\|_{L^\infty(\mu_s)}$ is the $\mu_s$-essential supremum of $\|g\|$, and $Df$ is the
Fréchet derivative of $f$ on all of $E$ (taken to be $0$ at points where $f$ is not
differentiable), a function from $E$ to the continuous linear maps $E \to F$, measured in the
operator norm. -/
noncomputable def eC1NormOn [NormedSpace ℝ E] [NormedSpace ℝ F] [MeasurableSpace E]
    (f : E → F) (s : Set E) (μ : Measure E := by volume_tac) : ℝ≥0∞ :=
  eLpNorm f ∞ (μ.restrict s) + eLpNorm (fderiv ℝ f) ∞ (μ.restrict s)

variable [InnerProductSpace ℝ E] [InnerProductSpace ℝ F]

/-- **Hessian operator within a set.** Let $E$ be a real Hilbert space, let $f : E \to \mathbb{R}$,
let $s \subseteq E$ and let $x \in E$. Write $D^2 f(x)$ for the second Fréchet derivative of $f$
within $s$ at $x$, that is, the derivative within $s$ at $x$ of the map sending $y$ to the
derivative of $f$ within $s$ at $y$; it is a continuous bilinear form on $E$. The Hessian
operator of $f$ within $s$ at $x$ is the continuous linear map $Hf(x) : E \to E$ determined by
$\langle Hf(x)\, u, v \rangle = D^2 f(x)(u, v)$ for all $u, v \in E$. -/
noncomputable def H [CompleteSpace E] (f : E → ℝ) (s : Set E) (x : E) : E →L[ℝ] E :=
  InnerProductSpace.continuousLinearMapOfBilin (fderivWithin ℝ (fderivWithin ℝ f s) s x)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- **Frobenius norm.** Let $E$ and $F$ be finite-dimensional real inner product spaces. The
Frobenius norm of a continuous linear map $T : E \to F$ is
$\|T\|_F = \sqrt{\operatorname{tr}(T^* T)}$, where $T^* : F \to E$ is the adjoint of $T$ and the
trace is taken on $E$. -/
noncomputable def frobeniusNorm (T : E →L[ℝ] F) : ℝ :=
  √ ((T.toLinearMap.adjoint ∘ₗ T).trace ℝ E)

open Classical in
/-- **Second elementary symmetric function of the eigenvalues.** Let $E$ be a finite-dimensional
real inner product space of dimension $n$. If $T : E \to E$ is a symmetric linear map with
eigenvalues $\lambda_1, \dots, \lambda_n$, listed with multiplicity, then
$\sigma_2(T) = \sum_{1 \le i < j \le n} \lambda_i \lambda_j$. If $T$ is not symmetric, then
$\sigma_2(T) = 0$ by convention. -/
noncomputable def σ₂ (T : E →L[ℝ] E) : ℝ :=
  if hT : T.IsSymmetric then
    ∑ j, ∑ i < j, hT.eigenvalues rfl i * hT.eigenvalues rfl j
  else
    0

end Definitions

local notation "‖" f "‖_C¹(" s ")" => eC1NormOn f s volume

local notation "‖" T "‖_F" => frobeniusNorm T

local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)

local notation "B₁(0)" => ball 0 1

/-! ### Solutions of the equation in terms of the definitions above -/

section Reduction

open PDE.SigmaTwo.Internal Set Filter
open scoped Topology RealInnerProductSpace

local notation "𝔹" => ball (0 : ℝ⁴) 1

-- The essential supremum over the ball bounds a continuous function pointwise.
private lemma norm_le_of_eLpNorm {G : Type*} [NormedAddCommGroup G] {f : ℝ⁴ → G}
    (hf : ContinuousOn f 𝔹) {M : ℝ≥0∞} (hM : eLpNorm f ⊤ (volume.restrict 𝔹) ≤ M) (hM' : M ≠ ⊤)
    {x : ℝ⁴} (hx : x ∈ 𝔹) : ‖f x‖ ≤ M.toReal := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ᵐ y ∂(volume.restrict 𝔹), ‖f y‖ₑ ≤ M := by
    rw [eLpNorm_exponent_top (hf.aestronglyMeasurable isOpen_ball.measurableSet)] at hM
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume.restrict 𝔹)] with y hy
      using hy.trans hM
  rw [ae_restrict_iff' isOpen_ball.measurableSet] at h1
  have h2 : ∀ᶠ y in 𝓝 x, y ∈ 𝔹 ∧ M.toReal < ‖f y‖ := by
    refine Eventually.and (isOpen_ball.mem_nhds hx) ?_
    exact ((hf.continuousAt (isOpen_ball.mem_nhds hx)).norm).eventually (lt_mem_nhds hcon)
  obtain ⟨t, ht1, ht2, ht3⟩ := _root_.mem_nhds_iff.mp h2
  have h3 : 0 < volume t := ht2.measure_pos volume ⟨x, ht3⟩
  refine h3.ne' (measure_mono_null (fun y hy => ?_) h1)
  obtain ⟨hy1, hy2⟩ := ht1 hy
  rw [mem_compl_iff, mem_ofPred_eq]
  intro hcon2
  have h4 := hcon2 hy1
  rw [← ofReal_norm, ENNReal.ofReal_le_iff_le_toReal hM'] at h4
  linarith

private lemma two_mul_sum_lt {n : ℕ} (a : Fin n → ℝ) :
    2 * ∑ j, ∑ i < j, a i * a j = (∑ i, a i) ^ 2 - ∑ i, a i ^ 2 := by
  have h1 : ∀ j, ∑ i < j, a i * a j = ∑ i, if i < j then a i * a j else 0 := fun j => by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    simp
  have h2 : ∑ j, ∑ i, (if i < j then a i * a j else 0)
      = ∑ j, ∑ i, (if j < i then a i * a j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · ring
    · rfl
  have h3 : (∑ i, a i) ^ 2 = ∑ j, ∑ i, a i * a j := by
    rw [sq, Finset.sum_mul_sum, Finset.sum_comm]
  have h4 : ∑ i, a i ^ 2 = ∑ j, ∑ i, (if i = j then a i * a j else 0) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [sq]
  simp only [h1]
  rw [two_mul]
  nth_rewrite 2 [h2]
  rw [h3, h4, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.ne, h.not_gt]
  · simp [h]
  · simp [h, h.ne', h.not_gt]

private lemma trace_adjoint_comp_self (T : ℝ⁴ →L[ℝ] ℝ⁴) {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ ℝ⁴) :
    (T.toLinearMap.adjoint ∘ₗ T).trace ℝ ℝ⁴ = ∑ i, ‖T (e i)‖ ^ 2 := by
  rw [LinearMap.trace_eq_sum_inner _ e]
  exact Finset.sum_congr rfl fun i _ => by
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
    exact real_inner_self_eq_norm_sq _

variable {u : ℝ⁴ → ℝ} {x : ℝ⁴}

private lemma inner_H (hu : ContDiffOn ℝ ∞ u 𝔹) (hx : x ∈ 𝔹) (v w : ℝ⁴) :
    ⟪H u 𝔹 x v, w⟫ = pd v (pd w u) x := by
  have hU : IsOpen 𝔹 := isOpen_ball
  have h1 : fderivWithin ℝ (fderivWithin ℝ u 𝔹) 𝔹 x = fderiv ℝ (fderiv ℝ u) x := by
    rw [fderivWithin_of_isOpen hU hx]
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [hU.mem_nhds hx] with y hy using fderivWithin_of_isOpen hU hy
  rw [H, InnerProductSpace.continuousLinearMapOfBilin_apply, h1, pd_pd_eq hU hu hx]

private lemma H_isSymmetric (hu : ContDiffOn ℝ ∞ u 𝔹) (hx : x ∈ 𝔹) :
    (H u 𝔹 x : ℝ⁴ →ₗ[ℝ] ℝ⁴).IsSymmetric := fun v w => by
  change ⟪H u 𝔹 x v, w⟫ = ⟪v, H u 𝔹 x w⟫
  rw [inner_H hu hx, real_inner_comm, inner_H hu hx, pd_comm isOpen_ball hu hx]

private lemma laplacian_eq_sum (hu : ContDiffOn ℝ ∞ u 𝔹) (hx : x ∈ 𝔹) {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ ℝ⁴) : Δ u x = ∑ i, ⟪H u 𝔹 x (e i), e i⟫ := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_H hu hx, pd_pd_eq isOpen_ball hu hx, iteratedFDeriv_two_apply]
  simp

-- The equation in terms of the Laplacian and the Hilbert-Schmidt norm of the Hessian.
private lemma equation (hu : ContDiffOn ℝ ∞ u 𝔹) (hx : x ∈ 𝔹) (h : σ₂ (H u 𝔹 x) = 1)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ ℝ⁴) :
    Δ u x ^ 2 - ∑ i, ‖H u 𝔹 x (e i)‖ ^ 2 = 2 := by
  have hs := H_isSymmetric hu hx
  have h1 : ∀ i, H u 𝔹 x (hs.eigenvectorBasis rfl i)
      = hs.eigenvalues rfl i • hs.eigenvectorBasis rfl i := fun i =>
    hs.apply_eigenvectorBasis rfl i
  rw [σ₂, dite_eq_left hs] at h
  have h2 := two_mul_sum_lt (hs.eigenvalues rfl)
  rw [h] at h2
  have h3 : Δ u x = ∑ i, hs.eigenvalues rfl i := by
    rw [laplacian_eq_sum hu hx (hs.eigenvectorBasis rfl)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h1, real_inner_smul_left, real_inner_self_eq_norm_sq, (hs.eigenvectorBasis rfl).norm_eq_one]
    simp
  have h4 : ∑ i, ‖H u 𝔹 x (e i)‖ ^ 2 = ∑ i, hs.eigenvalues rfl i ^ 2 := by
    rw [← trace_adjoint_comp_self _ e, trace_adjoint_comp_self _ (hs.eigenvectorBasis rfl)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h1, norm_smul, (hs.eigenvectorBasis rfl).norm_eq_one, mul_one, Real.norm_eq_abs, sq_abs]
  rw [h3, h4, ← h2]
  norm_num

private lemma frobeniusNorm_le (hu : ContDiffOn ℝ ∞ u 𝔹) (hx : x ∈ 𝔹) (h : σ₂ (H u 𝔹 x) = 1)
    (hpos : 0 < Δ u x) : frobeniusNorm (H u 𝔹 x) ≤ Δ u x := by
  have h1 := equation hu hx h (EuclideanSpace.basisFun (Fin 4) ℝ)
  rw [frobeniusNorm, trace_adjoint_comp_self _ (EuclideanSpace.basisFun (Fin 4) ℝ)]
  exact Real.sqrt_le_iff.mpr ⟨hpos.le, by linarith⟩

private lemma isSolution_of (hu : ContDiffOn ℝ ∞ u 𝔹) (hb : eC1NormOn u 𝔹 volume < ⊤)
    (hpos : ∀ x ∈ 𝔹, 0 < Δ u x) (hs : ∀ x ∈ 𝔹, σ₂ (H u 𝔹 x) = 1) :
    IsSolution u ((eC1NormOn u 𝔹 volume).toReal + 1) where
  smooth := hu
  abs_le x hx := by
    have h1 := norm_le_of_eLpNorm hu.continuousOn (M := eC1NormOn u 𝔹 volume) le_self_add hb.ne hx
    rw [Real.norm_eq_abs] at h1
    linarith
  grad_le x hx := by
    have h1 := norm_le_of_eLpNorm (f := fderiv ℝ u)
      (hu.fderiv_of_isOpen isOpen_ball (m := ∞) (by simp)).continuousOn
      (M := eC1NormOn u 𝔹 volume) le_add_self hb.ne hx
    linarith
  pos := hpos
  eqn x hx e := by
    rw [← equation hu hx (hs x hx) e]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← e.sum_sq_norm_inner_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_H hu hx, Real.norm_eq_abs, sq_abs]

end Reduction

/--
**Shankar–Yuan Hessian estimate for the sigma-2 equation in dimension four.** There is a function
$C : [0, \infty] \to \mathbb{R}$ with the following property. Let $B_1(0)$ be the open unit ball in
$\mathbb{R}^4$, and let $u : \mathbb{R}^4 \to \mathbb{R}$ be smooth ($C^\infty$) on $B_1(0)$ with
finite $C^1$ norm $\|u\|_{C^1(B_1(0))}$ with respect to Lebesgue measure. Suppose that for every
$x \in B_1(0)$ the Laplacian satisfies $\Delta u(x) > 0$ and the Hessian operator $Hu(x)$ of $u$
within $B_1(0)$ satisfies $\sigma_2(Hu(x)) = 1$, where $\sigma_2$ of a symmetric operator is the
second elementary symmetric function of its eigenvalues and $\sigma_2$ of a non-symmetric operator
is $0$. Then the Frobenius norm of the Hessian operator at the origin satisfies
$\|Hu(0)\|_F \le C(\|u\|_{C^1(B_1(0))})$.

Source: R. Shankar and Y. Yuan, `Hessian estimates for the sigma-2 equation in dimension four`, Annals of Math, 201 (2) 2025. Statement taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14), AnnalsChallenge/AnnalsOfMathematics/2025-201-2-HessianEstimates.lean Via leanprover/lean-eval@38361be, problem `annals_hessian_estimates`.
-/
public theorem theorem_1_1 : ∃ C : ℝ≥0∞ → ℝ, ∀ (u : ℝ⁴ → ℝ)
    (_smooth : ContDiffOn ℝ ∞ u B₁(0))
    (_bounded : ‖u‖_C¹(B₁(0)) < (∞ : ℝ≥0∞))
    (_positive_branch : ∀ x ∈ B₁(0), (Δ u) x > 0)
    (_solution : ∀ x ∈ B₁(0), σ₂ (H u B₁(0) x) = 1),
    ‖H u B₁(0) 0‖_F ≤ C (‖u‖_C¹(B₁(0))) := by
  choose C hC using fun t : ℝ≥0∞ =>
    PDE.SigmaTwo.Internal.exists_laplacian_bound (Λ := t.toReal + 1) (by positivity)
  refine ⟨C, fun u hu hb hpos hs => ?_⟩
  have h0 : (0 : ℝ⁴) ∈ ball (0 : ℝ⁴) 1 := by simp
  exact (frobeniusNorm_le hu h0 (hs 0 h0) (hpos 0 h0)).trans
    (hC _ u (isSolution_of hu hb hpos hs))

end HessianEstimates

end MathlibExt.Analysis.HessianEstimatesWanted
