/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.InnerProductSpace.Gleason.SubspaceWeight
public import MathlibExt.Analysis.InnerProductSpace.Gleason.Finite
public import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Frame functions on finite-dimensional subspaces

Let `H` be a separable complex Hilbert space and `f` a frame function on its unit sphere. For a
finite-dimensional subspace `M` of `H` of dimension at least `3`, the weights of the subspaces of
`M` (`SphereFrameFunction.weight`) can be normalized when the weight of `M` is nonzero
to give a frame function on its projection lattice. In this case Gleason's theorem in finite
dimensions (`gleason_theorem_finite`) gives a positive operator on `M` whose quadratic form
agrees with the quadratic extension `x ↦ ‖x‖² f (x / ‖x‖)` there. For zero weight, the zero
operator gives the same conclusion.

## Main declarations

* `SphereFrameFunction.quad`: the quadratic extension of `f`.
* `IsOrthProj.range_add`: the range of the sum of two orthogonal projections with `P Q = 0`
  is the sum of their ranges.
* `SphereFrameFunction.exists_isPositive_subspace`: the quadratic extension of `f` is the
  quadratic form of a positive operator on every finite-dimensional subspace of dimension at
  least `3`.

## References

* A. M. Gleason, *Measures on the closed subspaces of a Hilbert space*, J. Math. Mech. 6 (1957),
  885-893.
-/

@[expose] public section

-- The namespace is kept from the wanted statements of Gleason's theorem.
set_option linter.dupNamespace false

namespace MathlibExt.Analysis.Gleason

open Submodule
open scoped InnerProductSpace

/-- The range of the rank-one projection onto a unit vector `u` is the line through `u`. -/
private theorem range_rankOne_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {u : E} (hu : ‖u‖ = 1) :
    LinearMap.range (InnerProductSpace.rankOne ℂ u u : E →ₗ[ℂ] E) = ℂ ∙ u := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    simpa [InnerProductSpace.rankOne_apply] using smul_mem _ (⟪u, x⟫_ℂ) (mem_span_singleton_self u)
  · rw [span_singleton_le_iff_mem]
    exact ⟨u, by simp [InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hu]⟩

end MathlibExt.Analysis.Gleason

namespace MathlibExt.Analysis.GleasonWanted.Analysis

open Module Submodule InnerProductSpace
open scoped InnerProductSpace ComplexOrder

-- If `P` and `Q` are orthogonal projections with `P Q = 0`, then the range of `P + Q` is the sum of
-- the ranges of `P` and `Q`.
theorem IsOrthProj.range_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {P Q : E →L[ℂ] E} (hP : IsOrthProj P) (hQ : IsOrthProj Q)
    (hPQ : P * Q = 0) :
    LinearMap.range ((P + Q : E →L[ℂ] E) : E →ₗ[ℂ] E) =
      LinearMap.range (P : E →ₗ[ℂ] E) ⊔ LinearMap.range (Q : E →ₗ[ℂ] E) := by
  have hQP : Q * P = 0 := by
    have := congrArg star hPQ
    rwa [star_mul, hP.2.star_eq, hQ.2.star_eq, star_zero] at this
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact add_mem_sup (LinearMap.mem_range_self (P : E →ₗ[ℂ] E) x)
      (LinearMap.mem_range_self (Q : E →ₗ[ℂ] E) x)
  · refine sup_le ?_ ?_
    · rintro _ ⟨x, rfl⟩
      refine ⟨P x, ?_⟩
      have h1 : P (P x) = P x := by
        change (P * P) x = P x
        rw [hP.1.eq]
      have h2 : Q (P x) = 0 := by
        change (Q * P) x = 0
        rw [hQP]
        rfl
      simp [h1, h2]
    · rintro _ ⟨x, rfl⟩
      refine ⟨Q x, ?_⟩
      have h1 : Q (Q x) = Q x := by
        change (Q * Q) x = Q x
        rw [hQ.1.eq]
      have h2 : P (Q x) = 0 := by
        change (P * Q) x = 0
        rw [hPQ]
        rfl
      simp [h1, h2]

-- If `P` and `Q` are orthogonal projections with `P Q = 0`, then `⟪P x, Q y⟫ = 0`.
theorem IsOrthProj.inner_apply_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {P Q : E →L[ℂ] E} (hP : IsOrthProj P)
    (hPQ : P * Q = 0) (x y : E) : ⟪P x, Q y⟫_ℂ = 0 := by
  have h := hP.2.isSymmetric x (Q y)
  simp only [ContinuousLinearMap.coe_coe] at h
  rw [h]
  change ⟪x, (P * Q) y⟫_ℂ = 0
  rw [hPQ]
  simp

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace SphereFrameFunction

variable (f : SphereFrameFunction.{u, v} H)

/-- **Quadratic extension of a frame function.** Let $H$ be a complex Hilbert space and $f$ a frame
function on the unit sphere of $H$: a function from the unit vectors of $H$ to $\mathbb{R}$, written
$x \mapsto f(x)$, with $f(x) \ge 0$ for every unit vector $x$ and such that, for every Hilbert basis
$(b_\lambda)_{\lambda \in \Lambda}$ of $H$, the family $(f(b_\lambda))_{\lambda \in \Lambda}$ is
unconditionally summable with sum $1$. The quadratic extension of $f$ is the function
$F : H \to \mathbb{R}$ with $F(x) = \|x\|^2 f(x / \|x\|)$ for $x \ne 0$ and $F(0) = 0$. -/
noncomputable def quad (x : H) : ℝ :=
  ‖x‖ ^ 2 * f.onUnit ((‖x‖ : ℂ)⁻¹ • x)

-- The quadratic extension of `f` is nonnegative.
theorem quad_nonneg (x : H) : 0 ≤ f.quad x :=
  mul_nonneg (sq_nonneg _) (f.onUnit_nonneg _)

-- On a unit vector `x`, the quadratic extension of `f` is `f x`.
theorem quad_of_norm_eq_one {x : H} (hx : ‖x‖ = 1) : f.quad x = f.onUnit x := by
  simp [quad, hx]

-- On a subspace `M`, if `f` agrees on unit vectors with the quadratic form of an operator `T` on
-- `M`, then so does `f.quad` on all of `M`.
theorem quad_eq_of_onUnit_eq {M : Submodule ℂ H} (T : M →L[ℂ] M)
    (hT : ∀ z : M, ‖z‖ = 1 → f.onUnit z = (⟪T z, z⟫_ℂ).re) (z : M) :
    f.quad z = (⟪T z, z⟫_ℂ).re := by
  by_cases hz : z = 0
  · subst hz
    simp [quad]
  have hz' : (‖z‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hz
  set w : M := (‖z‖ : ℂ)⁻¹ • z with hw
  have hwn : ‖w‖ = 1 := norm_smul_inv_norm hz
  have hcoe : (‖(z : H)‖ : ℂ)⁻¹ • (z : H) = (w : H) := by simp [w]
  have hinner : ⟪T w, w⟫_ℂ = ((‖z‖ ^ 2 : ℝ)⁻¹ : ℝ) * ⟪T z, z⟫_ℂ := by
    simp only [w, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc]
    congr 1
    rw [← Complex.ofReal_inv, Complex.conj_ofReal]
    push_cast
    ring
  have hzn : ‖(z : H)‖ = ‖z‖ := rfl
  rw [quad, hcoe, hT w hwn, hinner, Complex.re_ofReal_mul, hzn]
  field_simp

variable [TopologicalSpace.SeparableSpace H]

-- `f.quad x ≤ ‖x‖²` for every `x`.
theorem quad_le (x : H) : f.quad x ≤ ‖x‖ ^ 2 :=
  mul_le_of_le_one_right (sq_nonneg _) (f.onUnit_le_one _)

-- For a unit vector `x` of a finite-dimensional subspace `K`, `f x` is at most the weight of `K`.
theorem onUnit_le_weight {K : Submodule ℂ H} [FiniteDimensional ℂ K] {x : H} (hxK : x ∈ K)
    (hx : ‖x‖ = 1) : f.onUnit x ≤ f.weight K := by
  have hsup := sup_orthogonal_inf_of_hasOrthogonalProjection
    ((span_singleton_le_iff_mem x K).mpr hxK)
  have hortho : (ℂ ∙ x) ⟂ (ℂ ∙ x)ᗮ ⊓ K := (isOrtho_orthogonal_right _).mono_right inf_le_left
  have h := f.weight_sup hortho
  rw [hsup, f.weight_span_singleton hx] at h
  have := f.weight_nonneg ((ℂ ∙ x)ᗮ ⊓ K)
  linarith

/-- **Frame function induced on a finite-dimensional subspace.** Let $H$ be a separable complex
Hilbert space and $f$ a frame function on the unit sphere of $H$: a function from the unit vectors
of $H$ to $\mathbb{R}$, written $x \mapsto f(x)$, with $f(x) \ge 0$ for every unit vector $x$ and
such that, for every Hilbert basis $(b_\lambda)_{\lambda \in \Lambda}$ of $H$, the family
$(f(b_\lambda))_{\lambda \in \Lambda}$ is unconditionally summable with sum $1$. For a subspace $K$
of $H$ spanned by a finite orthonormal family $e_1, \dots, e_n$ (with $n = 0$ for $K = 0$), the
weight $w(K)$ is $f(e_1) + \dots + f(e_n)$. Let $M$ be a finite-dimensional subspace of $H$ with
$w(M) \ne 0$. Then $P \mapsto w(\operatorname{ran} P) / w(M)$, for continuous linear operators $P$
on $M$, with $\operatorname{ran} P$ regarded as a subspace of $H$, is a frame function on the
projection lattice of $M$: it is nonnegative on orthogonal projections, additive on orthogonal
projections $P$, $Q$ of $M$ with $PQ = 0$, and equal to $1$ at the identity of $M$. -/
noncomputable def frameFunctionOn (M : Submodule ℂ H) [FiniteDimensional ℂ M]
    (hM : f.weight M ≠ 0) : FrameFunction M where
  μ P := f.weight ((LinearMap.range (P : M →ₗ[ℂ] M)).map M.subtype) / f.weight M
  nonneg _ _ := div_nonneg (f.weight_nonneg _) (f.weight_nonneg _)
  additive P Q hP hQ hPQ := by
    have hortho : (LinearMap.range (P : M →ₗ[ℂ] M)).map M.subtype ⟂
        (LinearMap.range (Q : M →ₗ[ℂ] M)).map M.subtype := by
      rw [isOrtho_iff_inner_eq]
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩ _ ⟨_, ⟨y, rfl⟩, rfl⟩
      simpa [Submodule.coe_inner] using hP.inner_apply_eq_zero hPQ x y
    rw [hP.range_add hQ hPQ, Submodule.map_sup, f.weight_sup hortho, add_div]
  normalized := by
    have : LinearMap.range ((1 : M →L[ℂ] M) : M →ₗ[ℂ] M) = ⊤ :=
      LinearMap.range_eq_top.mpr fun x => ⟨x, rfl⟩
    simp only [this, map_subtype_top]
    exact div_self hM

/-- **Gleason's theorem on finite-dimensional subspaces.** Let $H$ be a separable complex Hilbert
space, $f$ a frame function on the unit sphere of $H$: a function from the unit vectors of $H$ to
$\mathbb{R}$, written $x \mapsto f(x)$, with $f(x) \ge 0$ for every unit vector $x$ and such that,
for every Hilbert basis $(b_\lambda)_{\lambda \in \Lambda}$ of $H$, the family
$(f(b_\lambda))_{\lambda \in \Lambda}$ is unconditionally summable with sum $1$, and
$F(x) = \|x\|^2 f(x / \|x\|)$ for $x \ne 0$, $F(0) = 0$, its quadratic extension. For every
finite-dimensional subspace $M$ of $H$ of dimension at least $3$ there is a continuous linear
operator $T$ on $M$ that is positive (self-adjoint, with
$\operatorname{Re} \langle T x, x \rangle \ge 0$ for every $x \in M$) and satisfies
$F(z) = \operatorname{Re} \langle T z, z \rangle$ for every $z \in M$.

Source: A. M. Gleason, *Measures on the closed subspaces of a Hilbert space*, J. Math. Mech. 6
(1957), 885-893, §1 (p. 886, the restriction of a frame function to a closed subspace) and Theorem
3.5; the positivity of $T$ is derived here. -/
theorem exists_isPositive_subspace (M : Submodule ℂ H) [FiniteDimensional ℂ M]
    (hM : 3 ≤ finrank ℂ M) :
    ∃ T : M →L[ℂ] M, T.IsPositive ∧ ∀ z : M, f.quad z = (⟪T z, z⟫_ℂ).re := by
  by_cases hw : f.weight M = 0
  · refine ⟨0, ContinuousLinearMap.isPositive_zero, f.quad_eq_of_onUnit_eq 0 fun z hz => ?_⟩
    have h1 := f.onUnit_le_weight z.2 (by simpa using hz)
    have h2 := f.onUnit_nonneg z
    simp only [FunLike.coe_zero, Pi.zero_apply, inner_zero_left, Complex.zero_re]
    linarith
  have : CompleteSpace M := FiniteDimensional.completeSpace ℂ M
  obtain ⟨ρ, ⟨hρ, -, hμ⟩, -⟩ := gleason_theorem_finite hM (f.frameFunctionOn M hw)
  refine ⟨(f.weight M : ℂ) • ρ,
    hρ.smul_of_nonneg (Complex.zero_le_real.mpr (f.weight_nonneg M)),
    f.quad_eq_of_onUnit_eq _ fun z hz => ?_⟩
  have hP : IsOrthProj (rankOne ℂ z z) :=
    ⟨(isStarProjection_rankOne_self hz).isIdempotentElem,
      (isStarProjection_rankOne_self hz).isSelfAdjoint⟩
  have h := hμ _ hP
  have hrange : (LinearMap.range (rankOne ℂ z z : M →ₗ[ℂ] M)).map M.subtype =
      ℂ ∙ (z : H) := by
    rw [Gleason.range_rankOne_self hz, map_span, Set.image_singleton]
    rfl
  have htr : reTr (ρ * rankOne ℂ z z) = (⟪ρ z, z⟫_ℂ).re := by
    rw [reTr, ContinuousLinearMap.mul_def, comp_rankOne, trace_rankOne, ← inner_conj_symm,
      Complex.conj_re]
  simp only [frameFunctionOn, hrange, f.weight_span_singleton (by simpa using hz), htr] at h
  rw [div_eq_iff hw] at h
  rw [h, show ((f.weight M : ℂ) • ρ) z = (f.weight M : ℂ) • ρ z from rfl,
    inner_smul_left, Complex.conj_ofReal,
    Complex.re_ofReal_mul]
  ring

end SphereFrameFunction

end MathlibExt.Analysis.GleasonWanted.Analysis
