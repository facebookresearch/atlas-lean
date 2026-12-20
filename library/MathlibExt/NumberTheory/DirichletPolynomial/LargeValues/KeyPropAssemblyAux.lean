/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.StatementsAnalytic
public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.GramPoisson
public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.TraceBound

/-!
# The cubic trace bound for large values of the smoothed polynomial

This file proves the shape of Proposition 4.6 of
[Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]:
if the smoothed Dirichlet polynomial $D_N$ with
$1$-bounded coefficients satisfies $|D_N(t)| \ge N^{\sigma}$ on a non-empty finite set $W$, then
$$|W| N^{2\sigma} \le \Bigl(8 \max\bigl(0, \operatorname{Re} S - |W| G_N(0)^3\bigr)^{1/3}
+ 8 G_N(0)\Bigr) (N + 1),$$
where $S = \sum_{t_1, t_2, t_3 \in W} G_N(t_1 - t_2) G_N(t_2 - t_3) G_N(t_3 - t_1)$ is the cubic
trace of the Gram matrix. It follows from the singular value bound for the matrix
$(w(n/N) (n/N)^{it})_{t \in W, N \le n \le 2N}$, whose Gram matrix is
$(G_N(t_1 - t_2))_{t_1, t_2 \in W}$. The file also records the Poisson splitting
$G_N = g_0 + g'$ and the resulting expansion $S = S_0 + S_1 + S_2 + S_3$.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
-/

noncomputable section

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex Matrix
open scoped FourierTransform

/-! ### Poisson splitting and the expansion of the cubic trace -/

/-- **Poisson splitting of the Gram kernel.** For natural $N \ge 1$ and real $t$,
$G_N(t) = g_0(t) + g'(t)$, with $g_0(t) = N \hat h_t(0)$ and
$g'(t) = N \sum_{m \ne 0} \hat h_t(mN)$. -/
public theorem gramKernel_eq_gramMain_add_gramTail (N : ℕ) (hN : 1 ≤ N) (t : ℝ) :
    gramKernel N t = gramMain N t + gramTail N t := by
  rw [gramKernel_eq_tsum N hN t,
    tsum_int_eq_add_tsum_ne_zero (f := fun m : ℤ => 𝓕 (hFun t) (m * N))
      (summable_fourier_hFun_real (X := N) (by exact_mod_cast hN) t), gramMain, gramTail,
      mul_add]
  simp

/-- **Expansion of a cyclic triple sum of a sum.** For functions $f, f'$, the cyclic triple
sum of $f + f'$ is the sum of the eight cyclic triple sums obtained by choosing $f$ or $f'$ in
each factor, grouped by the number of factors $f'$. -/
public theorem tripleSum_add (W : Finset ℝ) (f f' : ℝ → ℂ) :
    tripleSum W (f + f') (f + f') (f + f') = tripleSum W f f f +
      (tripleSum W f' f f + tripleSum W f f' f + tripleSum W f f f') +
      (tripleSum W f' f' f + tripleSum W f' f f' + tripleSum W f f' f') +
      tripleSum W f' f' f' := by
  simp only [tripleSum, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

/-- **The cubic trace is $S_0 + S_1 + S_2 + S_3$.** For natural $N \ge 1$ and a finite set $W$
of reals, the cyclic triple sum of the Gram kernel over $W$ is the sum of the pieces
$S_0, S_1, S_2, S_3$. -/
public theorem tripleSum_gramKernel_eq (N : ℕ) (hN : 1 ≤ N) (W : Finset ℝ) :
    tripleSum W (gramKernel N) (gramKernel N) (gramKernel N) =
      cubicPiece0 N W + cubicPiece1 N W + cubicPiece2 N W + cubicPiece3 N W := by
  have h : gramKernel N = gramMain N + gramTail N :=
    funext fun t => gramKernel_eq_gramMain_add_gramTail N hN t
  rw [h, tripleSum_add]
  rfl

/-! ### The Gram matrix of the smoothed rows -/

-- The rows $(w(n/N) (n/N)^{it})_n$, indexed by `W`.
private def rowMatrix (N : ℕ) (W : Finset ℝ) : Matrix W (Finset.Icc N (2 * N)) ℂ :=
  fun t n => (weight (((n : ℕ) : ℝ) / N) : ℂ) * ((((n : ℕ) : ℝ) / N : ℝ) : ℂ) ^ (I * (t : ℝ))

private lemma cpow_I_mul_mul_conj {x : ℝ} (hx : 0 < x) (t s : ℝ) :
    (x : ℂ) ^ (I * t) * (starRingEnd ℂ) ((x : ℂ) ^ (I * s)) = (x : ℂ) ^ (I * (t - s)) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  rw [cpow_def_of_ne_zero hx0, cpow_def_of_ne_zero hx0, cpow_def_of_ne_zero hx0, ← exp_conj,
    ← exp_add, ← ofReal_log hx.le]
  congr 1
  simp only [map_mul, conj_ofReal, conj_I]
  ring

private lemma div_pos_of_mem_Icc {N n : ℕ} (hN : 1 ≤ N) (hn : n ∈ Finset.Icc N (2 * N)) :
    (0 : ℝ) < (n : ℝ) / N := by
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : (N : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  exact div_pos (by linarith) (by linarith)

private lemma weight_cpow_mul_star (x : ℝ) (hx : 0 < x) (w t s : ℝ) :
    (w : ℂ) * (x : ℂ) ^ (I * t) * (star (w : ℂ) * star ((x : ℂ) ^ (I * s))) =
      ((w ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ (I * ((t - s : ℝ) : ℂ)) := by
  have hc := cpow_I_mul_mul_conj hx t s
  rw [starRingEnd_apply] at hc
  rw [show star (w : ℂ) = w from conj_ofReal w,
    show ((t - s : ℝ) : ℂ) = (t : ℂ) - s by push_cast; rfl, ← hc]
  push_cast
  ring

private lemma rowMatrix_mul_conjTranspose (N : ℕ) (hN : 1 ≤ N) (W : Finset ℝ) (t s : W) :
    (rowMatrix N W * (rowMatrix N W)ᴴ) t s = gramKernel N ((t : ℝ) - s) := by
  rw [Matrix.mul_apply, gramKernel, ← Finset.sum_coe_sort (Finset.Icc N (2 * N))]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hpos := div_pos_of_mem_Icc hN n.2
  simp only [rowMatrix, conjTranspose_apply, star_mul', hFun]
  exact weight_cpow_mul_star _ hpos _ _ _

private lemma gramKernel_zero_eq (N : ℕ) :
    gramKernel N 0 = ((∑ n ∈ Finset.Icc N (2 * N), weight ((n : ℝ) / N) ^ 2 : ℝ) : ℂ) := by
  rw [gramKernel]
  push_cast
  refine Finset.sum_congr rfl fun n _ => ?_
  simp [hFun]

/-- **The Gram kernel at zero.** For natural $N$, $G_N(0) = \sum_{N \le n \le 2N} w(n/N)^2$ is
a real number in $[0, N + 1]$. -/
public theorem gramKernel_zero_re_mem (N : ℕ) :
    gramKernel N 0 = (((gramKernel N 0).re : ℝ) : ℂ) ∧ 0 ≤ (gramKernel N 0).re ∧
      (gramKernel N 0).re ≤ N + 1 := by
  rw [gramKernel_zero_eq]
  simp only [ofReal_re]
  refine ⟨trivial, Finset.sum_nonneg fun n _ => sq_nonneg _, ?_⟩
  calc ∑ n ∈ Finset.Icc N (2 * N), weight ((n : ℝ) / N) ^ 2
      ≤ ∑ _n ∈ Finset.Icc N (2 * N), (1 : ℝ) := Finset.sum_le_sum fun n _ =>
        pow_le_one₀ (weight_nonneg _) (weight_le_one _)
    _ = N + 1 := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
        show 2 * N + 1 - N = N + 1 by omega]
      push_cast
      ring

private lemma trace_gram (N : ℕ) (hN : 1 ≤ N) (W : Finset ℝ) :
    (rowMatrix N W * (rowMatrix N W)ᴴ).trace = W.card * gramKernel N 0 := by
  rw [trace]
  simp only [diag, rowMatrix_mul_conjTranspose N hN, sub_self, Finset.sum_const,
    Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]

private lemma trace_gram_cube (N : ℕ) (hN : 1 ≤ N) (W : Finset ℝ) :
    ((rowMatrix N W * (rowMatrix N W)ᴴ) ^ 3).trace =
      tripleSum W (gramKernel N) (gramKernel N) (gramKernel N) := by
  set A := rowMatrix N W * (rowMatrix N W)ᴴ with hA
  have hAe : ∀ t s : W, A t s = gramKernel N ((t : ℝ) - s) := rowMatrix_mul_conjTranspose N hN W
  rw [pow_three, Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, hAe, Finset.mul_sum]
  rw [tripleSum, ← Finset.sum_coe_sort W]
  refine Finset.sum_congr rfl fun t₁ _ => ?_
  rw [← Finset.sum_coe_sort W]
  refine Finset.sum_congr rfl fun t₂ _ => ?_
  rw [← Finset.sum_coe_sort W]
  refine Finset.sum_congr rfl fun t₃ _ => ?_
  ring

private lemma norm_mulVec_rowMatrix (N : ℕ) (hN : 1 ≤ N) (W : Finset ℝ) (a : ℕ → ℂ) (t : W) :
    ‖(rowMatrix N W *ᵥ fun n => a n) t‖ = ‖smoothedPoly N a t‖ := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hphase : smoothedPoly N a t = ((N : ℝ) : ℂ) ^ (I * (t : ℝ)) *
      (rowMatrix N W *ᵥ fun n => a n) t := by
    rw [mulVec, dotProduct, smoothedPoly, Finset.mul_sum, ← Finset.sum_coe_sort (Finset.Icc N _)]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hpos := div_pos_of_mem_Icc hN n.2
    have hsplit : ((n : ℕ) : ℂ) ^ (I * (t : ℝ)) =
        ((((n : ℕ) : ℝ) / N : ℝ) : ℂ) ^ (I * (t : ℝ)) * ((N : ℝ) : ℂ) ^ (I * (t : ℝ)) := by
      rw [← mul_cpow_ofReal_nonneg hpos.le hN0.le]
      congr 1
      push_cast
      have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
      exact (div_mul_cancel₀ _ hNc).symm
    simp only [rowMatrix]
    rw [hsplit]
    ring
  rw [hphase, norm_mul, norm_cpow_eq_rpow_re_of_pos hN0]
  simp

/-- **Cubic trace bound for large values.** Let
$N \ge 1$, let $a_n$ be $1$-bounded, let $\sigma$ be real and let $W$ be a non-empty finite set of
reals on which the smoothed polynomial satisfies $|D_N(t)| \ge N^{\sigma}$. Then, with
$S = \sum_{t_1, t_2, t_3 \in W} G_N(t_1 - t_2) G_N(t_2 - t_3) G_N(t_3 - t_1)$,
$$|W| N^{2\sigma} \le \Bigl(8 \max\bigl(0, \operatorname{Re} S - |W| G_N(0)^3\bigr)^{1/3}
+ 8 G_N(0)\Bigr)(N + 1).$$

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Proposition 4.6)][guth2024largevalues], whose bound has this shape; the form with
explicit constants and the full cubic trace is derived here. -/
public theorem card_mul_rpow_le_cubicTrace (N : ℕ) (hN : 1 ≤ N) (a : ℕ → ℂ)
    (ha : ∀ n, ‖a n‖ ≤ 1) (σ : ℝ) (W : Finset ℝ) (hW : W.Nonempty)
    (hlarge : ∀ t ∈ W, (N : ℝ) ^ σ ≤ ‖smoothedPoly N a t‖) :
    (W.card : ℝ) * (N : ℝ) ^ (2 * σ) ≤
      (8 * (max 0 ((tripleSum W (gramKernel N) (gramKernel N) (gramKernel N)).re -
          W.card * (gramKernel N 0).re ^ 3)) ^ ((1 : ℝ) / 3) + 8 * (gramKernel N 0).re) *
        (N + 1) := by
  have : Nonempty W := hW.to_subtype
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hcard : (0 : ℝ) < W.card := by exact_mod_cast hW.card_pos
  have hbound := sum_norm_sq_mulVec_le (rowMatrix N W) (fun n => a n)
  rw [trace_gram_cube N hN W, trace_gram N hN W] at hbound
  simp only [Fintype.card_coe, norm_mulVec_rowMatrix N hN W a] at hbound
  have hre : (((W.card : ℂ) * gramKernel N 0).re) = W.card * (gramKernel N 0).re := by
    simp
  rw [hre] at hbound
  have hsimp1 : ((W.card : ℝ) * (gramKernel N 0).re) ^ 3 / (W.card : ℝ) ^ 2 =
      W.card * (gramKernel N 0).re ^ 3 := by
    field_simp
  have hsimp2 : 8 * ((W.card : ℝ) * (gramKernel N 0).re) / W.card = 8 * (gramKernel N 0).re := by
    field_simp
  rw [hsimp1, hsimp2] at hbound
  -- Left side: the large values.
  have hlhs : (W.card : ℝ) * (N : ℝ) ^ (2 * σ) ≤ ∑ t : W, ‖smoothedPoly N a t‖ ^ 2 := by
    have : ∀ t : W, (N : ℝ) ^ (2 * σ) ≤ ‖smoothedPoly N a t‖ ^ 2 := by
      intro t
      have h1 := hlarge t t.2
      have h0 : (0 : ℝ) ≤ (N : ℝ) ^ σ := Real.rpow_nonneg hN0.le _
      rw [mul_comm, Real.rpow_mul hN0.le, Real.rpow_two]
      exact pow_le_pow_left₀ h0 h1 2
    calc (W.card : ℝ) * (N : ℝ) ^ (2 * σ) = ∑ _t : W, (N : ℝ) ^ (2 * σ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun t _ => this t
  -- Right side: the coefficients.
  have hcoef : ∑ j : (Finset.Icc N (2 * N)), ‖a j‖ ^ 2 ≤ N + 1 := by
    calc ∑ j : (Finset.Icc N (2 * N)), ‖a j‖ ^ 2 ≤ ∑ _j : (Finset.Icc N (2 * N)), (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => pow_le_one₀ (norm_nonneg _) (ha j)
      _ = N + 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Nat.card_Icc, nsmul_eq_mul,
          mul_one, show 2 * N + 1 - N = N + 1 by omega]
        push_cast
        ring
  have hfac : 0 ≤ 8 * (max 0 ((tripleSum W (gramKernel N) (gramKernel N) (gramKernel N)).re -
      W.card * (gramKernel N 0).re ^ 3)) ^ ((1 : ℝ) / 3) + 8 * (gramKernel N 0).re := by
    have := (gramKernel_zero_re_mem N).2.1
    have : 0 ≤ (max 0 ((tripleSum W (gramKernel N) (gramKernel N) (gramKernel N)).re -
        W.card * (gramKernel N 0).re ^ 3)) ^ ((1 : ℝ) / 3) :=
      Real.rpow_nonneg (le_max_left _ _) _
    positivity
  calc (W.card : ℝ) * (N : ℝ) ^ (2 * σ) ≤ ∑ t : W, ‖smoothedPoly N a t‖ ^ 2 := hlhs
    _ ≤ _ := hbound
    _ ≤ _ := mul_le_mul_of_nonneg_left hcoef hfac

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
