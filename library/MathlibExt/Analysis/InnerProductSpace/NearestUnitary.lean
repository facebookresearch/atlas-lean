/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Basic

/-! # A nearest unitary in operator norm from a full singular value decomposition -/

open ContinuousLinearMap
open scoped InnerProductSpace

namespace OrthonormalBasis

/-- **A full singular value decomposition gives a nearest unitary in operator norm.**
Let $T$ act on a nonzero finite-dimensional real or complex inner product space. Suppose two
orthonormal bases $(e_i)$ and $(f_i)$ satisfy $Te_i=s_i f_i$ with $s_i\ge0$. The unitary $U$
that sends $e_i$ to $f_i$ has $\|T-U\|_{\mathrm{op}}=\max_i |s_i-1|$, and no unitary $W$ has
smaller operator-norm distance from $T$. Zero singular values are allowed.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer,
[§7F, Exercise 27(a,b), p. 296](https://linear.axler.net/LADR4e.pdf#page=310), for the given
ordered singular values and full singular bases. The order-independent formulation is derived
here. -/
public theorem opNorm_nearest_unitary_of_singular_bases {K E ι : Type*} [RCLike K]
    [NormedAddCommGroup E] [InnerProductSpace K E] [Fintype ι] [Nonempty ι] (T : E →L[K] E)
    (e f : OrthonormalBasis ι K E) (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hT : ∀ i, T (e i) = (s i : K) • f i) :
    let U := e.equiv f (Equiv.refl ι)
    ‖T - U.toLinearIsometry.toContinuousLinearMap‖ =
        Finset.univ.sup' Finset.univ_nonempty (fun i => |s i - 1|) ∧
      ∀ W : E ≃ₗᵢ[K] E, ‖T - U.toLinearIsometry.toContinuousLinearMap‖ ≤
        ‖T - W.toLinearIsometry.toContinuousLinearMap‖ := by
  classical
  intro U
  let M := Finset.univ.sup' Finset.univ_nonempty (fun i => |s i - 1|)
  have hM (i : ι) : |s i - 1| ≤ M := Finset.le_sup' (fun j => |s j - 1|) (Finset.mem_univ i)
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM (Classical.arbitrary ι))
  -- Testing a competing unitary on each right singular vector gives a lower bound.
  have lower (W : E ≃ₗᵢ[K] E) : M ≤ ‖T - W.toLinearIsometry.toContinuousLinearMap‖ := by
    refine Finset.sup'_le _ _ ?_; intro i _
    have hi := abs_norm_sub_norm_le (T (e i)) (W (e i))
    have hnorm : ‖T (e i)‖ = s i := by
      rw [hT, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (hs i), f.norm_eq_one, mul_one]
    rw [hnorm, W.norm_map, e.norm_eq_one] at hi
    exact hi.trans ((T - W.toLinearIsometry.toContinuousLinearMap).le_opNorm (e i) |>.trans_eq
      (by rw [e.norm_eq_one, mul_one]))
  let A := T - U.toLinearIsometry.toContinuousLinearMap
  have he (i : ι) : A (e i) = ((s i : K) - 1) • f i := by
    change T (e i) - U (e i) = _
    rw [hT, show U (e i) = f i from e.equiv_apply_basis f (Equiv.refl _) i, sub_smul, one_smul]
  -- In the matched bases the error scales coordinate i by s_i - 1, including at s_i = 0.
  have coord (x : E) (i : ι) : ⟪f i, A x⟫_K = ⟪e i, x⟫_K * ((s i : K) - 1) := by
    nth_rw 1 [← e.sum_repr' x]
    simp only [map_sum, map_smul, he, smul_smul, f.orthonormal.inner_right_fintype]
  have hscalar (i : ι) : ‖(s i : K) - 1‖ = |s i - 1| := by
    simpa only [RCLike.ofReal_sub, RCLike.ofReal_one] using
      (RCLike.norm_ofReal (K := K) (s i - 1))
  have upper : ‖A‖ ≤ M := by
    apply A.opNorm_le_bound hM₀; intro x
    apply le_of_sq_le_sq _ (mul_nonneg hM₀ (norm_nonneg _))
    calc ‖A x‖ ^ 2 = ∑ i, ‖⟪e i, x⟫_K‖ ^ 2 * |s i - 1| ^ 2 := by
           rw [← f.sum_sq_norm_inner_right]
           simp only [coord, norm_mul, mul_pow, hscalar]
         _ ≤ ∑ i, ‖⟪e i, x⟫_K‖ ^ 2 * M ^ 2 := Finset.sum_le_sum fun i _ =>
           mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hM i) 2) (sq_nonneg _)
         _ = (M * ‖x‖) ^ 2 := by
           rw [← Finset.sum_mul, e.sum_sq_norm_inner_right, mul_pow, mul_comm]
  exact ⟨le_antisymm upper (lower U), fun W => upper.trans (lower W)⟩

end OrthonormalBasis
