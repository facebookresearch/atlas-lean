/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.Compact

/-!
# The projection lemma

The projection lemma of Kempe, Kitaev and Regev compares the low end of the spectrum of a sum
$H_1 + H_2$ with that of $H_1$ restricted to the null space $S$ of $H_2$. If $H_2$ vanishes on
$S$ and is at least $J$ on the orthogonal complement of $S$, and $\|H_1\| \le K$ with
$J > 2K$, then every lower bound $e$ of $H_1$ on $S$ gives the lower bound
$e - K^2/(J - 2K)$ for $H_1 + H_2$ everywhere, while on $S$ the two forms agree. It is the first
step of the locality reductions from $k$-local to $2$-local Hamiltonians.

The lemma is proved first for linear maps on a finite-dimensional complex inner product space
and then for complex square matrices, with the quadratic form
$\langle x, M x\rangle = \operatorname{Re}(x^* M x)$ and the squared Euclidean norm
$\|x\|^2 = \operatorname{Re}(x^* x)$ on vectors $x : \iota \to \mathbb{C}$.

The lower bound needs $e \le K$, which holds automatically when $S \ne 0$; without it the
statement fails when $S = 0$, where every real number is a lower bound of $H_1$ on $S$.

## References

* J. Kempe, A. Kitaev and O. Regev, *The complexity of the local Hamiltonian problem*,
  SIAM J. Comput. 35 (2006), 1070-1097 (arXiv:quant-ph/0406180), Lemma 1.
* J. Kempe and O. Regev, *3-local Hamiltonian is QMA-complete*, Quantum Inf. Comput. 3 (2003),
  258-264 (arXiv:quant-ph/0302079).
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA

set_option autoImplicit false

open scoped InnerProductSpace Matrix

-- The scalar core of the lemma: for $a = \|x_1\|$ and $b = \|x_2\|$, minimizing over $b$.
private lemma projection_scalar_bound {a b e K J : ℝ} (hJ : 2 * K < J) (he : e ≤ K) :
    (e - K ^ 2 / (J - 2 * K)) * (a ^ 2 + b ^ 2) ≤
      e * a ^ 2 - 2 * K * a * b + (J - K) * b ^ 2 := by
  have hd : 0 < J - 2 * K := by linarith
  have hc0 : 0 ≤ K ^ 2 / (J - 2 * K) := by positivity
  have key : K ^ 2 / (J - 2 * K) * (J - 2 * K) = K ^ 2 := div_mul_cancel₀ _ hd.ne'
  have hsq : (J - 2 * K) *
      (K ^ 2 / (J - 2 * K) * a ^ 2 - 2 * K * a * b + (J - 2 * K) * b ^ 2) =
        (K * a - (J - 2 * K) * b) ^ 2 := by
    linear_combination a ^ 2 * key
  have h1 : 0 ≤ K ^ 2 / (J - 2 * K) * a ^ 2 - 2 * K * a * b + (J - 2 * K) * b ^ 2 := by
    have := sq_nonneg (K * a - (J - 2 * K) * b)
    rw [← hsq] at this
    exact nonneg_of_mul_nonneg_right (by linarith) hd
  nlinarith [mul_nonneg hc0 (sq_nonneg b), mul_nonneg (sub_nonneg.2 he) (sq_nonneg b)]

-- A cross term $\operatorname{Re}\langle u, A v\rangle$ is at least $-K \|u\| \|v\|$.
private lemma neg_le_re_inner_of_norm_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (A : E →ₗ[ℂ] E) {K : ℝ} (hA : ∀ x, ‖A x‖ ≤ K * ‖x‖) (u v : E) :
    -(K * (‖u‖ * ‖v‖)) ≤ (⟪u, A v⟫_ℂ).re := by
  have h := neg_abs_le (⟪u, A v⟫_ℂ).re
  have h2 := (RCLike.abs_re_le_norm (⟪u, A v⟫_ℂ)).trans (norm_inner_le_norm (𝕜 := ℂ) u (A v))
  have h3 := mul_le_mul_of_nonneg_left (hA v) (norm_nonneg u)
  simp only [RCLike.re_to_complex] at h2
  nlinarith

/-- **Projection lemma for linear maps.** Let $E$ be a finite-dimensional complex inner product
space and $A, B$ linear maps on $E$ with $B$ symmetric. Let $S = \ker B$, and suppose that
$\operatorname{Re}\langle x, B x\rangle \ge J \|x\|^2$ for every $x \in S^\perp$, that
$\|A x\| \le K \|x\|$ for every $x$, where $J > 2K$, and that
$\operatorname{Re}\langle x, A x\rangle \ge e \|x\|^2$ for every $x \in S$, where $e \le K$.
Then $\operatorname{Re}\langle x, (A + B) x\rangle \ge (e - K^2/(J - 2K)) \|x\|^2$ for every
$x \in E$.

Source: J. Kempe, A. Kitaev and O. Regev, *The complexity of the local Hamiltonian problem*,
SIAM J. Comput. 35 (2006), 1070-1097 (arXiv:quant-ph/0406180), Lemma 1. -/
theorem projection_lemma_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (A B : E →ₗ[ℂ] E) (hB : B.IsSymmetric)
    {J K e : ℝ} (hJK : 2 * K < J) (heK : e ≤ K)
    (hA : ∀ x, ‖A x‖ ≤ K * ‖x‖)
    (hgap : ∀ x ∈ (LinearMap.ker B)ᗮ, J * ‖x‖ ^ 2 ≤ (⟪x, B x⟫_ℂ).re)
    (he : ∀ x ∈ LinearMap.ker B, e * ‖x‖ ^ 2 ≤ (⟪x, A x⟫_ℂ).re) (x : E) :
    (e - K ^ 2 / (J - 2 * K)) * ‖x‖ ^ 2 ≤ (⟪x, (A + B) x⟫_ℂ).re := by
  obtain ⟨y, hy, z, hz, rfl⟩ := (LinearMap.ker B).exists_add_mem_mem_orthogonal x
  have hBy : B y = 0 := hy
  have hyz : ⟪y, z⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal hy hz
  have hyBz : ⟪y, B z⟫_ℂ = 0 := by rw [← hB, hBy, inner_zero_left]
  have hnorm : ‖y + z‖ ^ 2 = ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
    have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) y z hyz
    nlinarith [this]
  have hc1 := neg_le_re_inner_of_norm_le A hA y z
  have hc2 := neg_le_re_inner_of_norm_le A hA z y
  have hc3 := neg_le_re_inner_of_norm_le A hA z z
  have hexp : (⟪y + z, (A + B) (y + z)⟫_ℂ).re = (⟪y, A y⟫_ℂ).re + (⟪y, A z⟫_ℂ).re +
      (⟪z, A y⟫_ℂ).re + (⟪z, A z⟫_ℂ).re + (⟪z, B z⟫_ℂ).re := by
    simp only [LinearMap.add_apply, map_add, hBy, inner_add_left, inner_add_right, hyBz,
      Complex.add_re, Complex.zero_re, add_zero]
    ring
  rw [hexp, hnorm]
  have hmain := projection_scalar_bound (a := ‖y‖) (b := ‖z‖) hJK heK
  have h1 := he y hy
  have h2 := hgap z hz
  nlinarith

section Matrix

variable {ι : Type*} [Fintype ι]

-- The Euclidean inner product of two coordinate vectors.
private lemma inner_toLp_toLp (x y : ι → ℂ) :
    ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫_ℂ = star x ⬝ᵥ y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

-- The squared Euclidean norm of a coordinate vector.
private lemma norm_toLp_sq (x : ι → ℂ) : ‖WithLp.toLp 2 x‖ ^ 2 = (star x ⬝ᵥ x).re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_toLp_toLp, RCLike.re_to_complex]

-- The Euclidean linear map of a matrix acts on coordinates by matrix-vector multiplication.
private lemma toEuclideanLin_toLp [DecidableEq ι] (M : Matrix ι ι ℂ) (x : ι → ℂ) :
    Matrix.toEuclideanLin M (WithLp.toLp 2 x) = WithLp.toLp 2 (M *ᵥ x) := rfl

/-- **Projection lemma, equality on the null space.** For complex square matrices $H_1, H_2$ and a
vector $x$ with $H_2 x = 0$, the quadratic forms of $H_1 + H_2$ and $H_1$ agree at $x$:
$\operatorname{Re}(x^* (H_1 + H_2) x) = \operatorname{Re}(x^* H_1 x)$.

Source: J. Kempe, A. Kitaev and O. Regev, *The complexity of the local Hamiltonian problem*,
SIAM J. Comput. 35 (2006), 1070-1097 (arXiv:quant-ph/0406180), Lemma 1, upper bound. -/
theorem projection_lemma_eq_of_mulVec_eq_zero (H1 H2 : Matrix ι ι ℂ) {x : ι → ℂ}
    (hx : H2 *ᵥ x = 0) :
    (star x ⬝ᵥ ((H1 + H2) *ᵥ x)).re = (star x ⬝ᵥ (H1 *ᵥ x)).re := by
  rw [Matrix.add_mulVec, hx, add_zero]

/-- **Projection lemma.** Let $H_1, H_2$ be complex $\iota \times \iota$ matrices with $H_2$
Hermitian, and let $S = \{x \mid H_2 x = 0\}$. Write
$\langle x, M x\rangle = \operatorname{Re}(x^* M x)$ and $\|x\|^2 = \operatorname{Re}(x^* x)$.
Suppose that $\langle x, H_2 x\rangle \ge J \|x\|^2$ for every $x$ orthogonal to $S$, that
$\|H_1 x\|^2 \le K^2 \|x\|^2$ for every $x$, where $K \ge 0$ and $J > 2K$, and that
$\langle x, H_1 x\rangle \ge e \|x\|^2$ for every $x \in S$, where $e \le K$. Then
$\langle x, (H_1 + H_2) x\rangle \ge (e - K^2/(J - 2K)) \|x\|^2$ for every $x$.

The hypothesis $e \le K$ holds whenever $S \ne 0$; it is needed when $S = 0$.

Source: J. Kempe, A. Kitaev and O. Regev, *The complexity of the local Hamiltonian problem*,
SIAM J. Comput. 35 (2006), 1070-1097 (arXiv:quant-ph/0406180), Lemma 1. -/
theorem projection_lemma (H1 H2 : Matrix ι ι ℂ) (hH2 : H2.IsHermitian) {J K e : ℝ}
    (hK : 0 ≤ K) (hJK : 2 * K < J) (heK : e ≤ K)
    (hH1 : ∀ x : ι → ℂ, (star (H1 *ᵥ x) ⬝ᵥ (H1 *ᵥ x)).re ≤ K ^ 2 * (star x ⬝ᵥ x).re)
    (hgap : ∀ x : ι → ℂ, (∀ y : ι → ℂ, H2 *ᵥ y = 0 → star y ⬝ᵥ x = 0) →
      J * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ (H2 *ᵥ x)).re)
    (he : ∀ x : ι → ℂ, H2 *ᵥ x = 0 → e * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ (H1 *ᵥ x)).re)
    (x : ι → ℂ) :
    (e - K ^ 2 / (J - 2 * K)) * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ ((H1 + H2) *ᵥ x)).re := by
  classical
  have hmem : ∀ v : EuclideanSpace ℂ ι,
      v ∈ LinearMap.ker (Matrix.toEuclideanLin H2) ↔ H2 *ᵥ v.ofLp = 0 := by
    intro v
    rw [LinearMap.mem_ker, ← WithLp.toLp_ofLp 2 v, toEuclideanLin_toLp, WithLp.ofLp_toLp]
    exact ⟨fun h => by simpa using congrArg WithLp.ofLp h, fun h => by rw [h]; rfl⟩
  have key := projection_lemma_inner (Matrix.toEuclideanLin H1) (Matrix.toEuclideanLin H2)
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH2) hJK heK ?_ ?_ ?_ (WithLp.toLp 2 x)
  · rwa [← map_add, toEuclideanLin_toLp, inner_toLp_toLp,
      norm_toLp_sq] at key
  · intro v
    have h := hH1 v.ofLp
    rw [← norm_toLp_sq, ← norm_toLp_sq, ← toEuclideanLin_toLp, WithLp.toLp_ofLp] at h
    have hv := norm_nonneg v
    have hAv := norm_nonneg (Matrix.toEuclideanLin H1 v)
    nlinarith [mul_nonneg hK hv]
  · intro v hv
    have h := hgap v.ofLp (fun y hy => by
      rw [← inner_toLp_toLp, WithLp.toLp_ofLp]
      exact Submodule.inner_right_of_mem_orthogonal ((hmem (WithLp.toLp 2 y)).2 hy) hv)
    rwa [← norm_toLp_sq, ← inner_toLp_toLp, ← toEuclideanLin_toLp, WithLp.toLp_ofLp] at h
  · intro v hv
    have h := he v.ofLp ((hmem v).1 hv)
    rwa [← norm_toLp_sq, ← inner_toLp_toLp, ← toEuclideanLin_toLp, WithLp.toLp_ofLp] at h

/-- **A lower bound on a nonzero null space is at most the norm bound.** For complex square
matrices $H_1, H_2$ with $\|H_1 x\|^2 \le K^2 \|x\|^2$ for every $x$, where $K \ge 0$, if
$\operatorname{Re}(x^* H_1 x) \ge e \|x\|^2$ for every $x$ with $H_2 x = 0$ and some nonzero
$x_0$ has $H_2 x_0 = 0$, then $e \le K$. -/
theorem le_of_lowerBound_on_mulVec_eq_zero (H1 H2 : Matrix ι ι ℂ) {K e : ℝ} (hK : 0 ≤ K)
    (hH1 : ∀ x : ι → ℂ, (star (H1 *ᵥ x) ⬝ᵥ (H1 *ᵥ x)).re ≤ K ^ 2 * (star x ⬝ᵥ x).re)
    (he : ∀ x : ι → ℂ, H2 *ᵥ x = 0 → e * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ (H1 *ᵥ x)).re)
    {x₀ : ι → ℂ} (hx₀ : x₀ ≠ 0) (hx₀S : H2 *ᵥ x₀ = 0) : e ≤ K := by
  have h := he x₀ hx₀S
  have hcs := re_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 x₀) (WithLp.toLp 2 (H1 *ᵥ x₀))
  have hb := hH1 x₀
  rw [inner_toLp_toLp, RCLike.re_to_complex] at hcs
  rw [← norm_toLp_sq] at h hb
  rw [← norm_toLp_sq] at hb
  have hpos : 0 < ‖WithLp.toLp 2 x₀‖ := by
    rw [norm_pos_iff]
    exact fun h0 => hx₀ (by simpa using congrArg WithLp.ofLp h0)
  have hA := norm_nonneg (WithLp.toLp 2 (H1 *ᵥ x₀))
  have hAle : ‖WithLp.toLp 2 (H1 *ᵥ x₀)‖ ≤ K * ‖WithLp.toLp 2 x₀‖ := by
    nlinarith [mul_nonneg hK hpos.le]
  have : e * ‖WithLp.toLp 2 x₀‖ ^ 2 ≤ K * ‖WithLp.toLp 2 x₀‖ ^ 2 := by nlinarith
  exact le_of_mul_le_mul_right this (by positivity)

/-- **The minimum of a quadratic form over unit vectors exists.** For a complex square matrix
$M$ over a nonempty finite index type, the set of values $\operatorname{Re}(x^* M x)$ over
vectors with $\operatorname{Re}(x^* x) = 1$ has a least element. -/
theorem exists_isLeast_unit_quadForm [Nonempty ι] (M : Matrix ι ι ℂ) :
    ∃ m : ℝ, IsLeast {r | ∃ x : ι → ℂ, (star x ⬝ᵥ x).re = 1 ∧
      (star x ⬝ᵥ (M *ᵥ x)).re = r} m := by
  classical
  have hcont : Continuous fun v : EuclideanSpace ℂ ι => (⟪v, Matrix.toEuclideanLin M v⟫_ℂ).re :=
    Complex.continuous_re.comp
      (continuous_id.inner (Matrix.toEuclideanLin M).continuous_of_finiteDimensional)
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hne : (Metric.sphere (0 : EuclideanSpace ℂ ι) 1).Nonempty :=
    ⟨EuclideanSpace.single i 1, by simp⟩
  obtain ⟨v, hv, hmin⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℂ ι) 1).exists_isMinOn hne hcont.continuousOn
  have hunit : ∀ x : ι → ℂ, (star x ⬝ᵥ x).re = 1 ↔
      WithLp.toLp 2 x ∈ Metric.sphere (0 : EuclideanSpace ℂ ι) 1 := by
    intro x
    rw [mem_sphere_zero_iff_norm, ← norm_toLp_sq]
    constructor
    · intro h
      have h0 := norm_nonneg (WithLp.toLp 2 x)
      nlinarith
    · intro h
      rw [h, one_pow]
  refine ⟨(⟪v, Matrix.toEuclideanLin M v⟫_ℂ).re, ⟨v.ofLp, ?_, ?_⟩, ?_⟩
  · rw [hunit, WithLp.toLp_ofLp]
    exact hv
  · rw [← inner_toLp_toLp, ← toEuclideanLin_toLp, WithLp.toLp_ofLp]
  · rintro r ⟨x, hx, rfl⟩
    have h : (⟪v, Matrix.toEuclideanLin M v⟫_ℂ).re ≤
        (⟪WithLp.toLp 2 x, Matrix.toEuclideanLin M (WithLp.toLp 2 x)⟫_ℂ).re :=
      hmin ((hunit x).1 hx)
    rwa [← inner_toLp_toLp, ← toEuclideanLin_toLp]

/-- **Projection lemma for minima.** Under the hypotheses of the projection lemma, suppose that
$e$ is the minimum of $\operatorname{Re}(x^* H_1 x)$ over unit vectors $x \in S$, attained at
some unit vector $x_0 \in S$. Then the minimum $m$ of $\operatorname{Re}(x^* (H_1 + H_2) x)$ over
unit vectors satisfies $e - K^2/(J - 2K) \le m \le e$.

Source: J. Kempe, A. Kitaev and O. Regev, *The complexity of the local Hamiltonian problem*,
SIAM J. Comput. 35 (2006), 1070-1097 (arXiv:quant-ph/0406180), Lemma 1. -/
theorem projection_lemma_isLeast (H1 H2 : Matrix ι ι ℂ) (hH2 : H2.IsHermitian) {J K e : ℝ}
    (hK : 0 ≤ K) (hJK : 2 * K < J)
    (hH1 : ∀ x : ι → ℂ, (star (H1 *ᵥ x) ⬝ᵥ (H1 *ᵥ x)).re ≤ K ^ 2 * (star x ⬝ᵥ x).re)
    (hgap : ∀ x : ι → ℂ, (∀ y : ι → ℂ, H2 *ᵥ y = 0 → star y ⬝ᵥ x = 0) →
      J * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ (H2 *ᵥ x)).re)
    (he : ∀ x : ι → ℂ, H2 *ᵥ x = 0 → e * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ (H1 *ᵥ x)).re)
    {x₀ : ι → ℂ} (hx₀S : H2 *ᵥ x₀ = 0) (hx₀ : (star x₀ ⬝ᵥ x₀).re = 1)
    (hx₀e : (star x₀ ⬝ᵥ (H1 *ᵥ x₀)).re = e) {m : ℝ}
    (hm : IsLeast {r | ∃ x : ι → ℂ, (star x ⬝ᵥ x).re = 1 ∧
      (star x ⬝ᵥ ((H1 + H2) *ᵥ x)).re = r} m) :
    e - K ^ 2 / (J - 2 * K) ≤ m ∧ m ≤ e := by
  have hx₀ne : x₀ ≠ 0 := by
    rintro rfl
    simp at hx₀
  have heK := le_of_lowerBound_on_mulVec_eq_zero H1 H2 hK hH1 he hx₀ne hx₀S
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx, hxm⟩ := hm.1
    have h := projection_lemma H1 H2 hH2 hK hJK heK hH1 hgap he x
    rw [hx, mul_one, hxm] at h
    exact h
  · refine hm.2 ⟨x₀, hx₀, ?_⟩
    rw [projection_lemma_eq_of_mulVec_eq_zero H1 H2 hx₀S, hx₀e]

end Matrix

end Cslib.Complexity.Classes.QMA
