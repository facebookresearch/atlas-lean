/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import MathlibExt.LinearAlgebra.Matrix.Hankel
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Hankel determinants of finite weighted moments

For the classical indexing of the moment determinant, see the
[NIST Digital Library of Mathematical Functions, (18.2.27)](https://dlmf.nist.gov/18.2.E27).
For finitely many nodes with nonnegative weights, square-root weights exhibit the moment matrix
as a Gram matrix.
-/

public section

namespace Matrix

/-- **Integrality of a Hankel determinant.** Let $s_0,s_1,\ldots$ lie in a commutative ring. If the
first $2n-1$ terms are images of integers, then $\det(s_{i+j})_{0\le i,j<n}$ is also the image of
an integer. For $n=0$ there are no required terms and the determinant is $1$. -/
theorem exists_intCast_eq_det_hankelFin {R : Type*} [CommRing R] (n : ℕ) (s : ℕ → R)
    (hs : ∀ k < 2 * n - 1, ∃ z : ℤ, (z : R) = s k) :
    ∃ z : ℤ, (z : R) = (hankelFin n s).det := by
  have h (i j : Fin n) : ∃ z : ℤ, (z : R) = s (i.val + j.val) := hs _ (by omega)
  choose a ha using h
  refine ⟨(Matrix.of a).det, ?_⟩
  rw [Int.cast_det]
  exact congrArg Matrix.det (Matrix.ext fun i j ↦ ha i j)

/-- **Gram representation of a finite moment matrix.** For finitely many real nodes $x_t$ with
nonnegative weights $w_t$, put $s_k=\sum_t w_t x_t^k$. Then $(s_{i+j})_{0\le i,j<n}$ is the
Gram matrix of the $n$ vectors $(\sqrt{w_t}\,x_t^j)_t$, $0\le j<n$, in Euclidean space. -/
theorem hankelFin_eq_gram_of_sum_mul_pow {ι : Type*} [Fintype ι] (n : ℕ) (x w : ι → ℝ)
    (hw : ∀ t, 0 ≤ w t) :
    hankelFin n (fun k ↦ ∑ t, w t * x t ^ k) =
      gram ℝ (fun j : Fin n ↦ (WithLp.toLp 2 (fun t ↦ √(w t) * x t ^ (j : ℕ)) :
        EuclideanSpace ℝ ι)) := by
  ext i j
  simp only [hankelFin_apply, gram_apply, PiLp.inner_apply, Real.inner_apply, pow_add]
  apply Finset.sum_congr rfl
  intro t _
  calc
    _ = (√(w t)) ^ 2 * (x t ^ (i : ℕ) * x t ^ (j : ℕ)) := by rw [Real.sq_sqrt (hw t)]
    _ = _ := by ring

/-- **Positive semidefiniteness of a finite moment matrix.** For any finite family of real nodes
$x_t$ with weights $w_t\ge0$ and any $n\ge0$, the matrix with entries
$\sum_t w_t x_t^{i+j}$ for $0\le i,j<n$ is positive semidefinite. -/
theorem posSemidef_hankelFin_sum_mul_pow {ι : Type*} [Fintype ι] (n : ℕ) (x w : ι → ℝ)
    (hw : ∀ t, 0 ≤ w t) : (hankelFin n (fun k ↦ ∑ t, w t * x t ^ k)).PosSemidef := by
  rw [hankelFin_eq_gram_of_sum_mul_pow n x w hw]
  exact posSemidef_gram _ _

/-- **Strict positivity with enough distinct nodes.** Let $s_k=\sum_t w_t x_t^k$ for a finite
family of real nodes and nonnegative weights. If $n$ of the nodes have distinct values and
strictly positive weights, then $(s_{i+j})_{0\le i,j<n}$ is positive definite. Other nodes
may be repeated or have zero weight. -/
theorem posDef_hankelFin_of_distinct_nodes {ι : Type*} [Fintype ι] {n : ℕ} (x w : ι → ℝ)
    (hw : ∀ t, 0 ≤ w t) (e : Fin n → ι) (hx : Function.Injective (x ∘ e))
    (he : ∀ i, 0 < w (e i)) : (hankelFin n (fun k ↦ ∑ t, w t * x t ^ k)).PosDef := by
  rw [hankelFin_eq_gram_of_sum_mul_pow n x w hw]
  apply posDef_gram_of_linearIndependent
  refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
  suffices c = 0 by simp [this]
  apply eq_zero_of_forall_index_sum_mul_pow_eq_zero hx
  intro j
  let ev : EuclideanSpace ℝ ι →ₗ[ℝ] ℝ := PiLp.projₗ 2 _ (e j)
  have hj := congrArg ev hc
  simp only [map_sum, map_smul, map_zero] at hj
  change ∑ k : Fin n, c k * (√(w (e j)) * x (e j) ^ (k : ℕ)) = 0 at hj
  have hzero : √(w (e j)) * (∑ k : Fin n, c k * x (e j) ^ (k : ℕ)) = 0 := by
    rw [Finset.mul_sum]
    simpa only [mul_left_comm] using hj
  exact (mul_eq_zero.mp hzero).resolve_left (Real.sqrt_pos.2 (he j)).ne'

end Matrix
