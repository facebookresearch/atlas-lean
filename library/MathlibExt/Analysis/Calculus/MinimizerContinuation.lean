/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import MathlibExt.Topology.Order.LocalExtr

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import MathlibExt.Analysis.Calculus.StrictLocalMinHessian

/-!
# Implicit-function continuation of a minimiser

Let $G(\theta,\phi)$ be a twice continuously differentiable objective in parameters
$\theta\in\mathbb R^p$ and data $\phi\in\mathbb R^d$, for example a negative log-likelihood, and
let $\theta_0$ minimise $G(\cdot,\phi_0)$ at an interior point of the parameter set. When the
Hessian in $\theta$ is invertible there, the minimiser continues to a continuously
differentiable function $\Psi$ of the data near $\phi_0$, whose derivative is given by the
Hessian and the mixed second derivative of $G$. This file proves that statement together with
the linear predictor for $\Psi(\phi+\Delta\phi)$ and its quadratic remainder, the mixed derivative
of the least-squares objective, and the strict local minimality of $\Psi(\phi)$ when the Hessian
is positive definite.

## Main statement

* `MathlibExt.MinimizerContinuation.exists_continuation`

## References

* For `MathlibExt.MinimizerContinuation.exists_continuation`, as credited on the repository page
  `graph/roadmap/Biology/systems-biology/stochastic-reaction-networks/`
  `stochastic-and-inverse-systems-biology/data-continuation-of-maximum-likelihood-estimates/`
  `implicit-function-continuation-of-the-maximum-likelihood-estimate.md`:
  [T. Cassidy, *A Continuation Technique for Maximum Likelihood Estimators in Biological
  Models*][cassidy2023continuation] (Methods, Eqs. (1)–(4), Theorem 1, Eqs. (6)–(9))
  (not read; unverified)
-/

open Filter Set Asymptotics Matrix ContinuousLinearMap
open scoped Topology

public section

namespace MathlibExt.MinimizerContinuation

variable {p d : ℕ}

-- The implicit function theorem on open product neighbourhoods, in any dimensions (main's
-- `EuclideanImplicitFunction.exists_unique_implicit_graph` asks for positive dimensions).
-- The proof follows that lemma's.
private lemma exists_implicit_graph {U : Set ((Fin d → ℝ) × (Fin p → ℝ))}
    {F : (Fin d → ℝ) × (Fin p → ℝ) → Fin p → ℝ} {a : Fin d → ℝ} {b : Fin p → ℝ} {k : ℕ}
    (hU : IsOpen U) (hF : ContDiffOn ℝ (k + 1 : ℕ) F U) (hp : (a, b) ∈ U)
    (hzero : F (a, b) = 0)
    (hi : (fderiv ℝ F (a, b) ∘L inr ℝ (Fin d → ℝ) (Fin p → ℝ)).IsInvertible) :
    ∃ (A : Set (Fin d → ℝ)) (B : Set (Fin p → ℝ)) (g : (Fin d → ℝ) → Fin p → ℝ),
      IsOpen A ∧ a ∈ A ∧ IsOpen B ∧ b ∈ B ∧ A ×ˢ B ⊆ U ∧ MapsTo g A B ∧
      g a = b ∧ ContDiffOn ℝ (k + 1 : ℕ) g A ∧
      (∀ x ∈ A, ∀ y ∈ B, F (x, y) = 0 ↔ y = g x) ∧
      ∀ x ∈ A, (fderiv ℝ F (x, g x) ∘L inr ℝ (Fin d → ℝ) (Fin p → ℝ)).IsInvertible ∧
        HasFDerivAt g (-(fderiv ℝ F (x, g x) ∘L inr ℝ (Fin d → ℝ) (Fin p → ℝ)).inverse ∘L
          (fderiv ℝ F (x, g x) ∘L inl ℝ (Fin d → ℝ) (Fin p → ℝ))) x := by
  let D (q : (Fin d → ℝ) × (Fin p → ℝ)) := fderiv ℝ F q ∘L inr ℝ (Fin d → ℝ) (Fin p → ℝ)
  have hn : ((k + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by simp
  have h₀ := (hF _ hp).contDiffAt (hU.mem_nhds hp)
  let g := h₀.implicitFunction hn hi
  have hgb : g a = b := h₀.implicitFunction_apply_self hn hi
  have hgc : ContDiffAt ℝ (k + 1 : ℕ) g a := h₀.contDiffAt_implicitFunction hn hi
  have hopenD : ContinuousAt D (a, b) := (h₀.continuousAt_fderiv hn).clm_comp continuousAt_const
  have hev : ∀ᶠ q in 𝓝 (a, b), q ∈ U ∧ (D q).IsInvertible ∧ (F q = 0 ↔ g q.1 = q.2) := by
    filter_upwards [hU.mem_nhds hp, hopenD.tendsto.eventually hi.eventually_nhds,
      h₀.eventually_apply_eq_iff_implicitFunction hn hi] with q hqU hqI hqG
    exact ⟨hqU, hqI, hzero ▸ hqG⟩
  obtain ⟨A₀, B, hoA₀, ha₀, hoB, hb, hrect⟩ := mem_nhds_prod_iff'.mp hev
  have hmap : ∀ᶠ x in 𝓝 a, g x ∈ B :=
    hgc.continuousAt.tendsto (hoB.mem_nhds (by rwa [hgb]))
  have hevA : ∀ᶠ x in 𝓝 a, (x ∈ A₀ ∧ g x ∈ B) ∧ ContDiffAt ℝ (k + 1 : ℕ) g x := by
    filter_upwards [hoA₀.mem_nhds ha₀, hmap, hgc.eventually (by simp)] with x hx hy hC
    exact ⟨⟨hx, hy⟩, hC⟩
  obtain ⟨A, hprop, hoA, ha⟩ := eventually_nhds_iff.mp hevA
  have hsub {x y} (hx : x ∈ A) (hy : y ∈ B) := hrect (show (x, y) ∈ A₀ ×ˢ B from
    ⟨(hprop x hx).1.1, hy⟩)
  refine ⟨A, B, g, hoA, ha, hoB, hb, fun z hz => (hsub hz.1 hz.2).1,
    fun x hx => (hprop x hx).1.2, hgb, fun x hx => (hprop x hx).2.contDiffWithinAt,
    fun x hx y hy => (hsub hx hy).2.2.trans eq_comm, ?_⟩
  intro x hx
  have hz := hsub hx (hprop x hx).1.2
  refine ⟨hz.2.1, ?_⟩
  have h₁ := (hF _ hz.1).contDiffAt (hU.mem_nhds hz.1)
  let g₁ := h₁.implicitFunction hn hz.2.1
  have hg₁ : g₁ x = g x := h₁.implicitFunction_apply_self hn hz.2.1
  have hcont : ContinuousAt g₁ x := (h₁.contDiffAt_implicitFunction hn hz.2.1).continuousAt
  have hB' : ∀ᶠ t in 𝓝 x, g₁ t ∈ B :=
    hcont.tendsto (hoB.mem_nhds (by rw [hg₁]; exact (hprop x hx).1.2))
  apply (h₁.hasStrictFDerivAt_implicitFunction hn hz.2.1).hasFDerivAt.congr_of_eventuallyEq
  filter_upwards [hoA.mem_nhds hx, hB', h₁.eventually_apply_implicitFunction hn hz.2.1]
    with t ht hBt heq
  exact (hsub ht hBt).2.2.mp (heq.trans (hz.2.2.mpr rfl))

-- Partial derivatives on a product are the full derivative composed with `inl` or `inr`.
private lemma fderiv_comp_prodMk_left {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : E × F → H} {x : E} {y : F} (h : DifferentiableAt ℝ f (x, y)) :
    fderiv ℝ (fun x' ↦ f (x', y)) x = fderiv ℝ f (x, y) ∘L inl ℝ E F :=
  (h.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x y)).fderiv

private lemma fderiv_comp_prodMk_right {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : E × F → H} {x : E} {y : F} (h : DifferentiableAt ℝ f (x, y)) :
    fderiv ℝ (fun y' ↦ f (x, y')) y = fderiv ℝ f (x, y) ∘L inr ℝ E F :=
  (h.hasFDerivAt.comp y (hasFDerivAt_prodMk_right x y)).fderiv

-- A coordinate of a derivative is the derivative of the coordinate.
private lemma fderiv_apply_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    {h : E → Fin m → ℝ} {x : E} (hh : DifferentiableAt ℝ h x) (v : E) (n : Fin m) :
    fderiv ℝ (fun y ↦ h y n) x v = fderiv ℝ h x v n := by
  have := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) n).hasFDerivAt.comp x
    hh.hasFDerivAt).fderiv
  rw [show (fun y ↦ h y n) = (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) n) ∘ h
    from rfl, this]
  rfl

-- The derivative of `y ↦ Df(y) u` is `w ↦ D²f(x) w u`.
private lemma fderiv_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (h : DifferentiableAt ℝ (fderiv ℝ f) x) (u w : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ f y u) x w = fderiv ℝ (fderiv ℝ f) x w u := by
  rw [fderiv_clm_apply h (differentiableAt_const u)]
  simp

private lemma eq_sum_single {m : ℕ} (v : Fin m → ℝ) : v = ∑ i, v i • Pi.single i (1 : ℝ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

-- A linear functional on `ℝ^m` vanishing on the standard basis is zero.
private lemma clm_eq_zero_of_single {m : ℕ} {L : (Fin m → ℝ) →L[ℝ] ℝ}
    (h : ∀ i, L (Pi.single i 1) = 0) : L = 0 := by
  ext v
  rw [eq_sum_single v, map_sum]
  simp [h]

-- The quadratic form of the matrix of a bilinear form.
private lemma dotProduct_mulVec_eq {m : ℕ} (B : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) →L[ℝ] ℝ)
    (v : Fin m → ℝ) :
    v ⬝ᵥ ((fun i j ↦ B (Pi.single j 1) (Pi.single i 1)) *ᵥ v) = B v v := by
  conv_rhs => rw [eq_sum_single v]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, dotProduct, mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

-- The matrix of a continuous linear map between coordinate spaces.
private lemma toMatrix'_coe {m n : ℕ} (L : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)) :
    LinearMap.toMatrix' (L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) = fun i j ↦ L (Pi.single j 1) i := by
  ext i j
  simp [LinearMap.toMatrix'_apply]

private lemma isInvertible_iff_isUnit_det {n : ℕ} (T : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :
    T.IsInvertible ↔ IsUnit (LinearMap.toMatrix' (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))).det := by
  rw [LinearMap.det_toMatrix', ← LinearMap.isUnit_iff_isUnit_det, Module.End.isUnit_iff]
  constructor
  · rintro ⟨e, rfl⟩
    exact e.bijective
  · intro hb
    exact ⟨(LinearEquiv.ofBijective (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) hb).toContinuousLinearEquiv,
      by ext; rfl⟩

private lemma toMatrix'_inverse {n : ℕ} {T : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} (hT : T.IsInvertible) :
    LinearMap.toMatrix' ((T.inverse : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :
        (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) =
      (LinearMap.toMatrix' (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))⁻¹ := by
  obtain ⟨e, rfl⟩ := hT
  rw [inverse_equiv]
  refine (Matrix.inv_eq_left_inv ?_).symm
  rw [← LinearMap.toMatrix'_comp]
  have : ((e.symm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) ∘ₗ
      ((e : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = LinearMap.id := by
    ext v
    simp
  rw [this, LinearMap.toMatrix'_id]

/-- **Implicit-function continuation of a minimiser.** Let $\Omega\subseteq\mathbb R^p$, let
$G(\theta,\phi)$ be a real function of $\theta\in\mathbb R^p$ and $\phi\in\mathbb R^d$ that is
twice continuously differentiable on $\operatorname{int}\Omega\times\mathbb R^d$, and let
$\theta_0\in\operatorname{int}\Omega$ minimise $G(\cdot,\phi_0)$ over $\Omega$. Write
$D_\theta G$ for the gradient in $\theta$, $D^2_\theta G$ for the Hessian in $\theta$, and
$D^2_{\theta\phi}G$ for the $p\times d$ matrix with entries
$\partial^2 G/\partial\phi_i\,\partial\theta_n$. Then:

1. $D_\theta G(\theta_0,\phi_0)=0$.
2. Suppose $D^2_\theta G(\theta_0,\phi_0)$ is invertible. There are an open neighbourhood $S$ of
   $\phi_0$ and a continuously differentiable map $\Psi:S\to\operatorname{int}\Omega$ with
   $\Psi(\phi_0)=\theta_0$ such that, for every $\phi\in S$, $D_\theta G(\Psi(\phi),\phi)=0$, the
   Hessian $D^2_\theta G(\Psi(\phi),\phi)$ is invertible, and

    $$D\Psi(\phi)=-\big[D^2_\theta G(\Psi(\phi),\phi)\big]^{-1}D^2_{\theta\phi}G(\Psi(\phi),\phi).$$

   For every $\phi\in S$, $\Psi(\phi+\Delta\phi)=\Psi(\phi)+D\Psi(\phi)\Delta\phi+o(|\Delta\phi|)$
   as $\Delta\phi\to0$, and the remainder is $O(|\Delta\phi|^2)$ when $D\Psi$ is Lipschitz on a
   neighbourhood of $\phi$ or $G$ is three times continuously differentiable on
   $\operatorname{int}\Omega\times\mathbb R^d$. If moreover $D^2_\theta G(\theta_0,\phi_0)$ is
   positive definite, then $D^2_\theta G(\theta,\phi)$ is positive definite for all
   $(\theta,\phi)$ near $(\theta_0,\phi_0)$, and $\Psi(\phi)$ is a strict local minimiser of
   $G(\cdot,\phi)$ for all $\phi$ near $\phi_0$.
3. If $G(\theta,\phi)=\sum_{i=1}^d\big(y_i(\theta)-\phi_i\big)^2$ for functions
   $y_1,\dots,y_d$ (the least-squares objective), then
   $\big(D^2_{\theta\phi}G\big)_{n,i}(\theta,\phi)=-2\,\partial y_i/\partial\theta_n(\theta)$
   for every $\theta\in\operatorname{int}\Omega$ and every $\phi$.

In the statement below, points of $\mathbb R^p$ and $\mathbb R^d$ are functions on `Fin p` and
`Fin d`, $G$ takes the pair $(\theta,\phi)$, and `grad`, `hess` and `mixed` are $D_\theta G$,
$D^2_\theta G$ and $D^2_{\theta\phi}G$, with each partial derivative a Fréchet derivative applied
to a standard basis vector `Pi.single n 1`. The matrix of $D\Psi(\phi)$ is the one with entries
`fderiv ℝ Ψ φ (Pi.single i 1) n`. A matrix $H$ counts as positive definite when
$v^\top Hv>0$ for every nonzero $v$, and a strict local minimiser is `IsStrictLocalMin`: the
value at the point is strictly below the value at every other point of some neighbourhood. The
page's model is an ordinary differential equation with observables $y_i(\theta)$ at the
measurement times, and its example objective is the Gaussian negative log-likelihood, which up to
constants and a positive factor is the least-squares objective. Allowing any objective as above
and, in item 3, any functions $y_i$ is introduced here; the page's model objective and
observables are the intended ones, and the differentiability of the $y_i$ follows from that of
$G$. The page's closing remark, that the continuation breaks down where $D^2_\theta G$ is
singular, is informal and has no counterpart here.

Source: as stated on the repository page
`graph/roadmap/Biology/systems-biology/stochastic-reaction-networks/`
`stochastic-and-inverse-systems-biology/data-continuation-of-maximum-likelihood-estimates/`
`implicit-function-continuation-of-the-maximum-likelihood-estimate.md`,
which credits [T. Cassidy, *A Continuation Technique for Maximum Likelihood Estimators in
Biological Models*][cassidy2023continuation] (Methods, Eqs. (1)–(4), Theorem 1 (implicit
function theorem, Eq. (5)), Eqs. (6)–(9) and the Numerical Implementation section) (not read;
unverified). -/
theorem exists_continuation (G : (Fin p → ℝ) × (Fin d → ℝ) → ℝ) (Ω : Set (Fin p → ℝ))
    (hG : ContDiffOn ℝ 2 G (interior Ω ×ˢ univ)) (θ₀ : Fin p → ℝ) (φ₀ : Fin d → ℝ)
    (hθ₀ : θ₀ ∈ interior Ω) (hmin : IsMinOn (fun θ ↦ G (θ, φ₀)) Ω θ₀) :
    let grad : (Fin p → ℝ) → (Fin d → ℝ) → Fin p → ℝ :=
      fun θ φ n ↦ fderiv ℝ (fun θ' ↦ G (θ', φ)) θ (Pi.single n 1)
    let hess : (Fin p → ℝ) → (Fin d → ℝ) → Matrix (Fin p) (Fin p) ℝ :=
      fun θ φ n m ↦ fderiv ℝ (fun θ' ↦ grad θ' φ n) θ (Pi.single m 1)
    let mixed : (Fin p → ℝ) → (Fin d → ℝ) → Matrix (Fin p) (Fin d) ℝ :=
      fun θ φ n i ↦ fderiv ℝ (fun φ' ↦ grad θ φ' n) φ (Pi.single i 1)
    grad θ₀ φ₀ = 0 ∧
    (IsUnit (hess θ₀ φ₀).det →
      ∃ S : Set (Fin d → ℝ), IsOpen S ∧ φ₀ ∈ S ∧ ∃ Ψ : (Fin d → ℝ) → Fin p → ℝ,
        ContDiffOn ℝ 1 Ψ S ∧ Ψ φ₀ = θ₀ ∧
        (∀ φ ∈ S, Ψ φ ∈ interior Ω ∧ grad (Ψ φ) φ = 0 ∧ IsUnit (hess (Ψ φ) φ).det ∧
          (fun n i ↦ fderiv ℝ Ψ φ (Pi.single i 1) n) = -(hess (Ψ φ) φ)⁻¹ * mixed (Ψ φ) φ ∧
          (fun Δ ↦ Ψ (φ + Δ) - Ψ φ - fderiv ℝ Ψ φ Δ) =o[𝓝 0] (fun Δ ↦ Δ) ∧
          ((∃ L, ∃ V ∈ 𝓝 φ, LipschitzOnWith L (fderiv ℝ Ψ) V) ∨
              ContDiffOn ℝ 3 G (interior Ω ×ˢ univ) →
            (fun Δ ↦ Ψ (φ + Δ) - Ψ φ - fderiv ℝ Ψ φ Δ) =O[𝓝 0] (fun Δ ↦ ‖Δ‖ ^ 2))) ∧
        ((∀ v ≠ 0, 0 < v ⬝ᵥ (hess θ₀ φ₀ *ᵥ v)) →
          (∀ᶠ x in 𝓝 (θ₀, φ₀), ∀ v ≠ 0, 0 < v ⬝ᵥ (hess x.1 x.2 *ᵥ v)) ∧
          ∀ᶠ φ in 𝓝 φ₀, IsStrictLocalMin (fun θ ↦ G (θ, φ)) (Ψ φ))) ∧
    ∀ y : (Fin p → ℝ) → Fin d → ℝ, (∀ θ φ, G (θ, φ) = ∑ i, (y θ i - φ i) ^ 2) →
      ∀ θ ∈ interior Ω, ∀ φ n i,
        mixed θ φ n i = -2 * fderiv ℝ (fun θ' ↦ y θ' i) θ (Pi.single n 1) := by
  intro grad hess mixed
  set U : Set ((Fin p → ℝ) × (Fin d → ℝ)) := interior Ω ×ˢ univ with hU
  have hUo : IsOpen U := isOpen_interior.prod isOpen_univ
  have hmemU : ∀ θ φ, θ ∈ interior Ω → (θ, φ) ∈ U := fun θ φ h ↦ ⟨h, mem_univ _⟩
  have hdiff : ∀ x ∈ U, DifferentiableAt ℝ G x := fun x hx ↦
    ((hG x hx).contDiffAt (hUo.mem_nhds hx)).differentiableAt (by norm_num)
  have hG1 : ContDiffOn ℝ 1 (fderiv ℝ G) U := hG.fderiv_of_isOpen hUo (by norm_num)
  have hdiff2 : ∀ x ∈ U, DifferentiableAt ℝ (fderiv ℝ G) x := fun x hx ↦
    ((hG1 x hx).contDiffAt (hUo.mem_nhds hx)).differentiableAt (by norm_num)
  -- The gradient in `θ` through the full derivative of `G`.
  have hgrad : ∀ θ φ, θ ∈ interior Ω → ∀ n,
      grad θ φ n = fderiv ℝ G (θ, φ) (Pi.single n 1, 0) := by
    intro θ φ hθ n
    change fderiv ℝ (fun θ' ↦ G (θ', φ)) θ (Pi.single n 1) = _
    rw [fderiv_comp_prodMk_left (hdiff _ (hmemU θ φ hθ))]
    rfl
  -- An interior minimiser is a stationary point.
  have hstat0 : grad θ₀ φ₀ = 0 := by
    have hlm : IsLocalMin (fun θ ↦ G (θ, φ₀)) θ₀ :=
      hmin.isLocalMin (mem_interior_iff_mem_nhds.mp hθ₀)
    funext n
    change fderiv ℝ (fun θ' ↦ G (θ', φ₀)) θ₀ (Pi.single n 1) = 0
    rw [hlm.fderiv_eq_zero]
    rfl
  -- The stationarity equation as a map of `(φ, θ)`.
  set U' : Set ((Fin d → ℝ) × (Fin p → ℝ)) := univ ×ˢ interior Ω with hU'
  have hU'o : IsOpen U' := isOpen_univ.prod isOpen_interior
  let F : (Fin d → ℝ) × (Fin p → ℝ) → Fin p → ℝ := fun x ↦ grad x.2 x.1
  have hFcd : ∀ k : ℕ, ContDiffOn ℝ (k + 2 : ℕ) G U → ContDiffOn ℝ (k + 1 : ℕ) F U' := by
    intro k hk
    have h1 : ContDiffOn ℝ (k + 1 : ℕ) (fderiv ℝ G) U :=
      hk.fderiv_of_isOpen hUo (le_of_eq (by push_cast; ring))
    have h2 : ContDiffOn ℝ (k + 1 : ℕ)
        (fun x : (Fin d → ℝ) × (Fin p → ℝ) ↦ fderiv ℝ G (x.2, x.1)) U' :=
      h1.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun x hx ↦ ⟨hx.2, mem_univ _⟩
    have h3 : ContDiffOn ℝ (k + 1 : ℕ) (fun x : (Fin d → ℝ) × (Fin p → ℝ) ↦
        fun n : Fin p ↦ fderiv ℝ G (x.2, x.1) (Pi.single n 1, 0)) U' :=
      contDiffOn_pi.2 fun n ↦ h2.clm_apply contDiffOn_const
    refine h3.congr fun x hx ↦ ?_
    funext n
    exact hgrad x.2 x.1 hx.2 n
  have hFdiff : ∀ x ∈ U', DifferentiableAt ℝ F x := fun x hx ↦
    (((hFcd 0 (by simpa using hG)) x hx).contDiffAt (hU'o.mem_nhds hx)).differentiableAt
      (by norm_num)
  -- The matrices of the two partial derivatives of `F` are the Hessian and the mixed derivative.
  have hmatR : ∀ φ θ, θ ∈ interior Ω → LinearMap.toMatrix'
      ((fderiv ℝ F (φ, θ) ∘L inr ℝ (Fin d → ℝ) (Fin p → ℝ) : (Fin p → ℝ) →L[ℝ] (Fin p → ℝ)) :
        (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ)) = hess θ φ := by
    intro φ θ hθ
    have hx : (φ, θ) ∈ U' := ⟨mem_univ _, hθ⟩
    have hd : DifferentiableAt ℝ (fun θ' ↦ F (φ, θ')) θ :=
      ((hFdiff _ hx).hasFDerivAt.comp θ (hasFDerivAt_prodMk_right φ θ)).differentiableAt
    rw [toMatrix'_coe, ← fderiv_comp_prodMk_right (hFdiff _ hx)]
    ext n m
    rw [← fderiv_apply_coord hd]
  have hmatL : ∀ φ θ, θ ∈ interior Ω → LinearMap.toMatrix'
      ((fderiv ℝ F (φ, θ) ∘L inl ℝ (Fin d → ℝ) (Fin p → ℝ) : (Fin d → ℝ) →L[ℝ] (Fin p → ℝ)) :
        (Fin d → ℝ) →ₗ[ℝ] (Fin p → ℝ)) = mixed θ φ := by
    intro φ θ hθ
    have hx : (φ, θ) ∈ U' := ⟨mem_univ _, hθ⟩
    have hd : DifferentiableAt ℝ (fun φ' ↦ F (φ', θ)) φ :=
      (((hFdiff _ hx).hasFDerivAt.comp φ (hasFDerivAt_prodMk_left φ θ)).differentiableAt :
        DifferentiableAt ℝ (F ∘ fun φ' ↦ (φ', θ)) φ)
    rw [toMatrix'_coe, ← fderiv_comp_prodMk_left (hFdiff _ hx)]
    ext n i
    rw [← fderiv_apply_coord hd]
  refine ⟨hstat0, fun hH ↦ ?_, ?_⟩
  · have hi : (fderiv ℝ F (φ₀, θ₀) ∘L inr ℝ (Fin d → ℝ) (Fin p → ℝ)).IsInvertible := by
      rw [isInvertible_iff_isUnit_det, hmatR φ₀ θ₀ hθ₀]
      exact hH
    obtain ⟨A, B, g, hAo, hφ₀A, hBo, hθ₀B, hAB, hmaps, hga, hgcd, huniq, hder⟩ :=
      exists_implicit_graph (k := 0) hU'o (hFcd 0 (by simpa using hG)) ⟨mem_univ _, hθ₀⟩
        hstat0 hi
    have hΩ : ∀ φ ∈ A, g φ ∈ interior Ω := fun φ hφ ↦ (hAB (mk_mem_prod hφ (hmaps hφ))).2
    have hzeroφ : ∀ φ ∈ A, grad (g φ) φ = 0 := fun φ hφ ↦
      (huniq φ hφ (g φ) (hmaps hφ)).mpr rfl
    have hgd : ∀ φ ∈ A, HasFDerivAt g (fderiv ℝ g φ) φ := fun φ hφ ↦
      (hder φ hφ).2.differentiableAt.hasFDerivAt
    refine ⟨A, hAo, hφ₀A, g, by simpa using hgcd, hga, fun φ hφ ↦
      ⟨hΩ φ hφ, hzeroφ φ hφ, ?_, ?_, hasFDerivAt_iff_isLittleO_nhds_zero.mp (hgd φ hφ), ?_⟩, ?_⟩
    · rw [← hmatR φ (g φ) (hΩ φ hφ), ← isInvertible_iff_isUnit_det]
      exact (hder φ hφ).1
    · have hfd := (hder φ hφ).2.fderiv
      have h1 : (fun n i ↦ fderiv ℝ g φ (Pi.single i 1) n : Matrix (Fin p) (Fin d) ℝ) =
          LinearMap.toMatrix' ((fderiv ℝ g φ : (Fin d → ℝ) →L[ℝ] (Fin p → ℝ)) :
            (Fin d → ℝ) →ₗ[ℝ] (Fin p → ℝ)) := (toMatrix'_coe _).symm
      rw [h1, hfd, ← hmatR φ (g φ) (hΩ φ hφ), ← hmatL φ (g φ) (hΩ φ hφ),
        ← toMatrix'_inverse (hder φ hφ).1, Matrix.neg_mul, ← LinearMap.toMatrix'_comp, ← map_neg]
      congr 1
    · intro hreg
      have hlip : ∃ L, ∃ V ∈ 𝓝 φ, LipschitzOnWith L (fderiv ℝ g) V := by
        rcases hreg with hreg | hG3
        · exact hreg
        · -- For a `C³` objective the continuation is `C²`, so its derivative is locally
          -- Lipschitz.
          obtain ⟨A₁, B₁, g₁, hA₁o, hφA₁, -, -, -, hmaps₁, hg₁a, hg₁cd, huniq₁, -⟩ :=
            exists_implicit_graph (k := 1) hU'o (hFcd 1 (by simpa using hG3))
              ⟨mem_univ _, hΩ φ hφ⟩ (hzeroφ φ hφ) (hder φ hφ).1
          have hg₁c : ContDiffAt ℝ 2 g₁ φ := by
            simpa using (hg₁cd φ hφA₁).contDiffAt (hA₁o.mem_nhds hφA₁)
          have hg₁B : g₁ φ ∈ B := by
            rw [hg₁a]
            exact hmaps hφ
          have heq : g =ᶠ[𝓝 φ] g₁ := by
            filter_upwards [hAo.mem_nhds hφ, hA₁o.mem_nhds hφA₁,
              hg₁c.continuousAt.tendsto (hBo.mem_nhds hg₁B)] with x hx hx₁ hxB
            exact ((huniq x hx (g₁ x) hxB).mp ((huniq₁ x hx₁ (g₁ x) (hmaps₁ hx₁)).mpr rfl)).symm
          exact ((hg₁c.congr_of_eventuallyEq heq).fderiv_right (m := 1)
            (by norm_num)).exists_lipschitzOnWith
      obtain ⟨L, V, hV, hLip⟩ := hlip
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hV (hAo.mem_nhds hφ))
      refine IsBigO.of_bound L ?_
      filter_upwards [Metric.ball_mem_nhds (0 : Fin d → ℝ) hr] with Δ hΔ
      have hΔr : ‖Δ‖ < r := by simpa using hΔ
      have hs : Metric.closedBall φ ‖Δ‖ ⊆ V ∩ A := fun z hz ↦
        hball (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) hΔr))
      have hφs : φ ∈ Metric.closedBall φ ‖Δ‖ := Metric.mem_closedBall_self (norm_nonneg _)
      have hφΔs : φ + Δ ∈ Metric.closedBall φ ‖Δ‖ := by simp [dist_eq_norm]
      have key := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (f := g) (f' := fderiv ℝ g) (φ := fderiv ℝ g φ) (C := L * ‖Δ‖)
        (fun z hz ↦ (hgd z (hs hz).2).hasFDerivWithinAt)
        (fun z hz ↦ (hLip.norm_sub_le (hs hz).1 (hs hφs).1).trans
          (by gcongr; simpa [dist_eq_norm] using hz))
        (convex_closedBall _ _) hφs hφΔs
      rw [add_sub_cancel_left] at key
      rw [norm_pow, norm_norm]
      calc ‖g (φ + Δ) - g φ - fderiv ℝ g φ Δ‖ ≤ L * ‖Δ‖ * ‖Δ‖ := key
        _ = L * ‖Δ‖ ^ 2 := by ring
    · intro hpd
      -- On `U`, the Hessian is the second derivative of `G` along the first factor.
      have hhessU : ∀ θ φ, θ ∈ interior Ω → ∀ n m, hess θ φ n m =
          fderiv ℝ (fderiv ℝ G) (θ, φ) (Pi.single m 1, 0) (Pi.single n 1, 0) := by
        intro θ φ hθ n m
        have hev : (fun θ' ↦ grad θ' φ n) =ᶠ[𝓝 θ]
            fun θ' ↦ fderiv ℝ G (θ', φ) (Pi.single n 1, 0) := by
          filter_upwards [isOpen_interior.mem_nhds hθ] with θ' hθ'
          exact hgrad θ' φ hθ' n
        have hd : HasFDerivAt (fun θ' ↦ fderiv ℝ G (θ', φ))
            (fderiv ℝ (fderiv ℝ G) (θ, φ) ∘L inl ℝ (Fin p → ℝ) (Fin d → ℝ)) θ :=
          (hdiff2 _ (hmemU θ φ hθ)).hasFDerivAt.comp θ (hasFDerivAt_prodMk_left θ φ)
        change fderiv ℝ (fun θ' ↦ grad θ' φ n) θ (Pi.single m 1) = _
        rw [hev.fderiv_eq, (hd.clm_apply (hasFDerivAt_const _ _)).fderiv]
        simp
      let Q : (Fin p → ℝ) × (Fin d → ℝ) → (Fin p → ℝ) → ℝ :=
        fun x v ↦ fderiv ℝ (fderiv ℝ G) x (v, 0) (v, 0)
      have hQ : ∀ x ∈ U, ∀ v, v ⬝ᵥ (hess x.1 x.2 *ᵥ v) = Q x v := by
        rintro ⟨θ, φ⟩ hx v
        let B := (fderiv ℝ (fderiv ℝ G) (θ, φ)).bilinearComp (inl ℝ (Fin p → ℝ) (Fin d → ℝ))
          (inl ℝ (Fin p → ℝ) (Fin d → ℝ))
        have hm : hess θ φ = fun i j ↦ B (Pi.single j 1) (Pi.single i 1) := by
          ext i j
          rw [hhessU θ φ hx.1 i j]
          rfl
        rw [hm, dotProduct_mulVec_eq]
        rfl
      have hD2 : ContinuousAt (fderiv ℝ (fderiv ℝ G)) (θ₀, φ₀) :=
        (hG1.continuousOn_fderiv_of_isOpen hUo le_rfl).continuousAt
          (hUo.mem_nhds (hmemU θ₀ φ₀ hθ₀))
      have hin : Continuous fun u : Fin p → ℝ ↦ ((u, 0) : (Fin p → ℝ) × (Fin d → ℝ)) :=
        continuous_id.prodMk continuous_const
      have hQcont : ∀ u, ContinuousAt
          (fun z : ((Fin p → ℝ) × (Fin d → ℝ)) × (Fin p → ℝ) ↦ Q z.1 z.2) ((θ₀, φ₀), u) := by
        intro u
        have hc : ContinuousAt (fun z : ((Fin p → ℝ) × (Fin d → ℝ)) × (Fin p → ℝ) ↦
            ((z.2, 0) : (Fin p → ℝ) × (Fin d → ℝ))) ((θ₀, φ₀), u) :=
          (hin.comp continuous_snd).continuousAt
        exact ((ContinuousAt.comp (g := fderiv ℝ (fderiv ℝ G))
          (f := fun z : ((Fin p → ℝ) × (Fin d → ℝ)) × (Fin p → ℝ) ↦ z.1) (x := ((θ₀, φ₀), u))
          hD2 continuousAt_fst).clm_apply hc).clm_apply hc
      obtain ⟨α, hα, hαmin⟩ : ∃ α > 0, ∀ u ∈ Metric.sphere (0 : Fin p → ℝ) 1,
          α ≤ Q (θ₀, φ₀) u := by
        by_cases hs : (Metric.sphere (0 : Fin p → ℝ) 1).Nonempty
        · have hc : Continuous fun u ↦ Q (θ₀, φ₀) u :=
            ((fderiv ℝ (fderiv ℝ G) (θ₀, φ₀)).continuous.comp hin).clm_apply hin
          obtain ⟨u, hu, humin⟩ := (isCompact_sphere 0 1).exists_isMinOn hs hc.continuousOn
          have hu0 : u ≠ 0 := by
            rintro rfl
            simp at hu
          refine ⟨Q (θ₀, φ₀) u, ?_, humin⟩
          rw [← hQ _ (hmemU θ₀ φ₀ hθ₀)]
          exact hpd u hu0
        · exact ⟨1, one_pos, fun u hu ↦ (hs ⟨u, hu⟩).elim⟩
      have hnear : ∀ᶠ x in 𝓝 (θ₀, φ₀), ∀ u ∈ Metric.sphere (0 : Fin p → ℝ) 1, α / 2 < Q x u :=
        (isCompact_sphere 0 1).eventually_forall_of_forall_eventually fun u hu ↦
          continuousAt_const.eventually_lt (hQcont u) ((half_lt_self hα).trans_le (hαmin u hu))
      have hpos : ∀ᶠ x in 𝓝 (θ₀, φ₀), ∀ v ≠ 0, 0 < v ⬝ᵥ (hess x.1 x.2 *ᵥ v) := by
        filter_upwards [hnear, hUo.mem_nhds (hmemU θ₀ φ₀ hθ₀)] with x hx hxU v hv
        rw [hQ x hxU v]
        have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
        have hu : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Fin p → ℝ) 1 := by
          simp [norm_smul, hvn.ne']
        have hscale : Q x (‖v‖⁻¹ • v) = (‖v‖⁻¹) ^ 2 * Q x v := by
          have : ((‖v‖⁻¹ • v, 0) : (Fin p → ℝ) × (Fin d → ℝ)) = ‖v‖⁻¹ • (v, 0) := by simp
          simp only [Q, this, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
          ring
        have h1 : 0 < (‖v‖⁻¹) ^ 2 * Q x v := hscale ▸ (half_pos hα).trans (hx _ hu)
        exact pos_of_mul_pos_right h1 (by positivity)
      refine ⟨hpos, ?_⟩
      have ht : Tendsto (fun φ ↦ (g φ, φ)) (𝓝 φ₀) (𝓝 (θ₀, φ₀)) := by
        have := ((hgd φ₀ hφ₀A).continuousAt.prodMk continuousAt_id).tendsto
        rwa [hga] at this
      filter_upwards [ht.eventually hpos, hAo.mem_nhds hφ₀A] with φ hφpos hφA
      have hmem := hmemU (g φ) φ (hΩ φ hφA)
      have hf2 : ContDiffAt ℝ 2 (fun θ ↦ G (θ, φ)) (g φ) :=
        ((hG _ hmem).contDiffAt (hUo.mem_nhds hmem)).comp (g φ)
          (contDiffAt_id.prodMk contDiffAt_const)
      have hfd2 : DifferentiableAt ℝ (fderiv ℝ (fun θ ↦ G (θ, φ))) (g φ) :=
        (hf2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      refine MetaMathlibExt.isStrictLocalMin_of_posDef_secondFDeriv hf2
        (clm_eq_zero_of_single fun n ↦ congrFun (hzeroφ φ hφA) n) fun v hv ↦ ?_
      have hm : hess (g φ) φ = fun i j ↦
          fderiv ℝ (fderiv ℝ fun θ ↦ G (θ, φ)) (g φ) (Pi.single j 1) (Pi.single i 1) := by
        ext i j
        exact fderiv_fderiv_apply hfd2 (Pi.single i 1) (Pi.single j 1)
      have := hφpos v hv
      rwa [hm, dotProduct_mulVec_eq] at this
  · intro y hy θ hθ φ n i
    -- Each observable is differentiable: `y_j = (G(θ, 0) - G(θ, e_j) + 1) / 2`.
    have hyd : ∀ j, DifferentiableAt ℝ (fun θ' ↦ y θ' j) θ := by
      intro j
      have hrepr : (fun θ' ↦ y θ' j) =
          fun θ' ↦ (1 / 2 : ℝ) * (G (θ', 0) - G (θ', Pi.single j 1) + 1) := by
        funext θ'
        rw [hy, hy]
        have hterm : ∀ k, (y θ' k - (0 : Fin d → ℝ) k) ^ 2 -
            (y θ' k - (Pi.single j 1 : Fin d → ℝ) k) ^ 2
            = (Pi.single j (2 * y θ' j - 1) : Fin d → ℝ) k := by
          intro k
          by_cases hk : k = j
          · subst hk
            simp
            ring
          · simp [hk]
        have hsum : ∑ k, (y θ' k - (0 : Fin d → ℝ) k) ^ 2 -
            ∑ k, (y θ' k - (Pi.single j 1 : Fin d → ℝ) k) ^ 2 = 2 * y θ' j - 1 := by
          rw [← Finset.sum_sub_distrib]
          simp only [hterm, Finset.sum_pi_single', Finset.mem_univ, ite_true]
        linarith
      have h1 : DifferentiableAt ℝ (fun θ' ↦ G (θ', 0)) θ :=
        ((hdiff _ (hmemU θ 0 hθ)).hasFDerivAt.comp θ
          (hasFDerivAt_prodMk_left θ (0 : Fin d → ℝ))).differentiableAt
      have h2 : DifferentiableAt ℝ (fun θ' ↦ G (θ', Pi.single j 1)) θ :=
        ((hdiff _ (hmemU θ (Pi.single j 1) hθ)).hasFDerivAt.comp θ
          (hasFDerivAt_prodMk_left θ (Pi.single j 1 : Fin d → ℝ))).differentiableAt
      rw [hrepr]
      exact ((h1.sub h2).add_const 1).const_mul (1 / 2 : ℝ)
    let c : Fin d → ℝ := fun k ↦ fderiv ℝ (fun θ' ↦ y θ' k) θ (Pi.single n 1)
    -- The gradient of the least-squares objective is affine in the data.
    have hgradLS : ∀ φ', grad θ φ' n = ∑ k, 2 * (y θ k - φ' k) * c k := by
      intro φ'
      have hfun : (fun θ' ↦ G (θ', φ')) = fun θ' ↦ ∑ k, (y θ' k - φ' k) ^ 2 :=
        funext fun θ' ↦ hy θ' φ'
      have hd : HasFDerivAt (fun θ' ↦ ∑ k, (y θ' k - φ' k) ^ 2)
          (∑ k, (2 * (y θ k - φ' k)) • fderiv ℝ (fun θ' ↦ y θ' k) θ) θ := by
        refine HasFDerivAt.fun_sum fun k _ ↦ ?_
        convert ((hyd k).hasFDerivAt.sub_const (φ' k)).pow 2 using 1
        simp
      change fderiv ℝ (fun θ' ↦ G (θ', φ')) θ (Pi.single n 1) = _
      rw [hfun, hd.fderiv]
      simp [c, mul_assoc]
    have hfun2 : (fun φ' ↦ grad θ φ' n) = fun φ' ↦ ∑ k, 2 * (y θ k - φ' k) * c k :=
      funext hgradLS
    have hd2 : HasFDerivAt (fun φ' : Fin d → ℝ ↦ ∑ k, 2 * (y θ k - φ' k) * c k)
        (∑ k, (-2 * c k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k) φ := by
      refine HasFDerivAt.fun_sum fun k _ ↦ ?_
      convert (((hasFDerivAt_apply (𝕜 := ℝ) k φ).const_sub (y θ k)).const_mul 2).mul_const
        (c k) using 1
      ext v
      simp
      ring
    change fderiv ℝ (fun φ' ↦ grad θ φ' n) φ (Pi.single i 1) = _
    rw [hfun2, hd2.fderiv]
    simp [c, Pi.single_apply]

end MathlibExt.MinimizerContinuation
