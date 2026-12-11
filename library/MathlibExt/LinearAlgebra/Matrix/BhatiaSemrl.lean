/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FunctionalAnalysis.BirkhoffJames
public import Mathlib.Analysis.CStarAlgebra.Matrix
import MathlibExt.Analysis.InnerProductSpace.ToeplitzHausdorff
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Vector witnesses for Birkhoff–James orthogonality of complex matrices

On the subspace of norm-maximizing directions, the pairings form the numerical range of a
compression. Its convexity turns directional witnesses into one vector with zero pairing.
-/

public section

open MathlibExt.Analysis.FunctionalAnalysis.BirkhoffJames
open MathlibExt.Analysis.InnerProductSpace.ToeplitzHausdorffWanted
open Metric Filter ContinuousLinearMap
open scoped Topology

namespace Matrix
namespace BhatiaSemrl

private abbrev H (n : ℕ) := EuclideanSpace ℂ (Fin (n + 1))

private lemma attain {n : ℕ} (A : H n →L[ℂ] H n) : ∃ x, ‖x‖ = 1 ∧ ‖A x‖ = ‖A‖ := by
  have nonempty : (sphere (0 : H n) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨x, hx, hm⟩ := (isCompact_sphere (0 : H n) 1).exists_isMaxOn nonempty
    A.continuous.norm.continuousOn
  have unit : ‖x‖ = 1 := by simpa using hx
  refine ⟨x, unit, le_antisymm (by simpa [unit] using A.le_opNorm x) ?_⟩
  exact opNorm_le_of_unit_norm (norm_nonneg _) fun y hy ↦ hm (by simpa using hy)

-- The nonnegative deficit in the operator norm bound satisfies the parallelogram identity.
private def topSpace {n : ℕ} (A : H n →L[ℂ] H n) : Submodule ℂ (H n) where
  carrier := {x | ‖A x‖ = ‖A‖ * ‖x‖}
  zero_mem' := by simp
  smul_mem' r x hx := by
    change ‖A x‖ = _ at hx; change ‖A (r • x)‖ = _; rw [map_smul, norm_smul, norm_smul, hx]; ring
  add_mem' {x y} hx hy := by
    change ‖A x‖ = _ at hx; change ‖A y‖ = _ at hy
    change ‖A (x + y)‖ = _
    have hsub := pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm (x - y)) 2
    rw [map_sub] at hsub
    have im := parallelogram_law_with_norm ℂ (A x) (A y)
    rw [hx, hy] at im
    have dom := congrArg (fun t : ℝ ↦ ‖A‖ ^ 2 * t) (parallelogram_law_with_norm ℂ x y)
    apply le_antisymm (A.le_opNorm _)
    rw [map_add]; apply le_of_sq_le_sq _ (norm_nonneg _); nlinarith only [hsub, im, dom]

private lemma directional {n : ℕ} (A B : H n →L[ℂ] H n) (h : BirkhoffJamesOrthogonal ℂ A B)
    (c : ℂ) : ∃ x, ‖x‖ = 1 ∧ ‖A x‖ = ‖A‖ ∧ 0 ≤ (c * inner ℂ (A x) (B x)).re := by
  let δ (j : ℕ) : ℝ := 1 / (j + 1 : ℝ)
  let C := c • B
  choose x unit norm using fun j : ℕ ↦ attain (A + (δ j : ℂ) • C)
  obtain ⟨y, hy, σ, mono, conv⟩ := (isCompact_sphere (0 : H n) 1).tendsto_subseq
    (fun j ↦ show x j ∈ sphere 0 1 by simpa using unit j)
  have dy : Tendsto (fun j ↦ δ (σ j)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp mono.tendsto_atTop
  have ax := A.continuous.continuousAt.tendsto.comp conv
  have cx := C.continuous.continuousAt.tendsto.comp conv
  have tconv : Tendsto (fun j ↦ A (x (σ j)) + (δ (σ j) : ℂ) • C (x (σ j))) atTop (𝓝 (A y)) := by
    simpa using ax.add ((Complex.continuous_ofReal.tendsto _ |>.comp dy).smul cx)
  have test (j : ℕ) : ‖A‖ ≤ ‖A (x j) + (δ j : ℂ) • C (x j)‖ := by
    change ‖A‖ ≤ ‖(A + (δ j : ℂ) • C) (x j)‖; rw [norm]
    simpa [C, smul_smul] using h ((δ j : ℂ) * c)
  have uy : ‖y‖ = 1 := by simpa using hy
  refine ⟨y, uy, le_antisymm (by simpa [uy] using A.le_opNorm y)
    (le_of_tendsto_of_tendsto' tendsto_const_nhds tconv.norm fun j ↦ test (σ j)), ?_⟩
  have support (j : ℕ) : 0 ≤ 2 * (inner ℂ (A (x j)) (C (x j))).re + δ j * ‖C (x j)‖ ^ 2 := by
    have hj : 0 < δ j := by dsimp [δ]; positivity
    have norm1 : ‖A (x j)‖ ≤ ‖A‖ := by simpa [unit] using A.le_opNorm (x j)
    have diff := pow_le_pow_left₀ (norm_nonneg _) (norm1.trans (test j)) 2
    rw [norm_add_sq (𝕜 := ℂ), inner_smul_right, norm_smul] at diff
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hj] at diff
    change _ ≤ ‖A (x j)‖ ^ 2 + 2 * ((δ j : ℂ) * inner ℂ (A (x j)) (C (x j))).re +
      (δ j * ‖C (x j)‖) ^ 2 at diff
    rw [Complex.re_ofReal_mul] at diff
    apply nonneg_of_mul_nonneg_left (b := δ j) _ hj
    nlinarith only [diff]
  have lim := (tendsto_const_nhds (x := (2 : ℝ))).mul
    (Complex.continuous_re.continuousAt.tendsto.comp (ax.inner cx))
  have lim' := lim.add (dy.mul (cx.norm.pow 2))
  have nonneg := le_of_tendsto_of_tendsto' tendsto_const_nhds lim' (fun j ↦ support (σ j))
  simp only [zero_mul, add_zero, C, smul_apply, inner_smul_right] at nonneg
  linarith


private lemma vectorCriterion {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (S R : E →L[ℂ] F)
    (dir : ∀ c : ℂ, ∃ x : E, ‖x‖ = 1 ∧ 0 ≤ (c * inner ℂ (S x) (R x)).re) :
    ∃ x : E, ‖x‖ = 1 ∧ inner ℂ (S x) (R x) = 0 := by
  let _ : ProperSpace E := FiniteDimensional.proper ℂ E
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let T : E →L[ℂ] E := R.adjoint.comp S
  have pair (u : E) : inner ℂ (T u) u = inner ℂ (S u) (R u) := R.adjoint_inner_left u (S u)
  have eq : numericalRange T = (fun u : E ↦ inner ℂ (T u) u) '' sphere 0 1 := by
    ext z; simp only [mem_numericalRange_iff, Set.mem_image, mem_sphere_zero_iff_norm]
  have closed : IsClosed (numericalRange T) := by
    rw [eq]; exact ((isCompact_sphere _ _).image (T.continuous.inner continuous_id)).isClosed
  have zero : 0 ∈ numericalRange T := by
    by_contra bad
    obtain ⟨f, t, neg, ht⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
      (toeplitz_hausdorff_general T) closed bad
    obtain ⟨x, hx, nonneg⟩ := dir (f 1)
    have val := neg _ (inner_mem_numericalRange T hx)
    rw [pair] at val
    have scalar (z : ℂ) : f z = f 1 * z := by
      simpa [smul_eq_mul, mul_comm] using f.map_smul z 1
    rw [scalar] at val; rw [map_zero] at ht; exact (not_lt_of_ge nonneg) (val.trans ht)
  obtain ⟨x, hx, ortho⟩ := zero
  exact ⟨x, hx, (pair x).symm.trans ortho⟩

private lemma op_iff {n : ℕ} (A B : H n →L[ℂ] H n) :
    BirkhoffJamesOrthogonal ℂ A B ↔ ∃ x, ‖x‖ = 1 ∧ ‖A x‖ = ‖A‖ ∧ inner ℂ (A x) (B x) = 0 := by
  constructor
  · intro h
    let M := topSpace A
    let R : M →L[ℂ] H n := B.comp M.subtypeL
    let S : M →L[ℂ] H n := A.comp M.subtypeL
    obtain ⟨u, hu, uv⟩ := vectorCriterion (E := M) (F := H n) S R (by
      intro c; obtain ⟨x, hx, hax, dir⟩ := directional A B h c
      let y : M := ⟨x, by change ‖A x‖ = ‖A‖ * ‖x‖; rw [hx, hax, mul_one]⟩
      exact ⟨y, hx, dir⟩)
    have top : ‖A u‖ = ‖A‖ * ‖u‖ := u.prop
    exact ⟨u, hu, by simpa [hu] using top, uv⟩
  · rintro ⟨x, hx, hA, ortho⟩ c
    have vec := (birkhoffJamesOrthogonal_iff_inner_eq_zero.mpr ortho) c
    rw [← hA]; refine vec.trans ?_; simpa [hx] using (A + c • B).le_opNorm x

end BhatiaSemrl

open scoped Matrix.Norms.L2Operator in
/-- **Bhatia–Šemrl unit-vector criterion for operator-norm orthogonality.**
Let $A,B$ be complex square matrices of positive order, with the Euclidean operator norm.
Then $\|A\|\le\|A+cB\|$ for every $c\in\mathbb C$ if and only if some unit vector $x$
simultaneously satisfies $\|Ax\|=\|A\|$ and $\langle Ax,Bx\rangle=0$.

Source: M. Martín, J. Merí, A. Quero, S. Roy and D. Sain, *A numerical range approach to
Birkhoff–James orthogonality with applications*, Banach Journal of Mathematical Analysis 18
(2024), article 24, doi:10.1007/s43037-024-00333-1; read in arXiv:2306.02638v1, §1, p. 3
(https://arxiv.org/pdf/2306.02638v1). They state the matrix criterion there, attributing it
to R. Bhatia and P. Šemrl, Theorem 1.1 of their 1999 paper. -/
theorem birkhoffJamesOrthogonal_iff_exists_unit_vector {n : ℕ}
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    BirkhoffJamesOrthogonal ℂ A B ↔ ∃ x : EuclideanSpace ℂ (Fin (n + 1)), ‖x‖ = 1 ∧
      ‖toEuclideanCLM (𝕜 := ℂ) A x‖ = ‖A‖ ∧
      inner ℂ (toEuclideanCLM (𝕜 := ℂ) A x) (toEuclideanCLM (𝕜 := ℂ) B x) = 0 := by
  rw [← l2_opNorm_toEuclideanCLM A, ← BhatiaSemrl.op_iff]
  unfold BirkhoffJamesOrthogonal
  simp only [← map_smul, ← map_add, l2_opNorm_toEuclideanCLM]

end Matrix
