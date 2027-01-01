/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Large values controlled by traces of powers

This file proves the linear algebra step of the Guth–Maynard large values estimate
([Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(§4, Lemmas 4.1 and 4.2)][guth2024largevalues]).

For nonnegative reals $x_1, \dots, x_k$ every $x_{i_0}$ is at most
$2 (\sum_i x_i^6 - (\sum_i x_i^2)^3 / k^2)^{1/6} + 2 ((\sum_i x_i^2) / k)^{1/2}$
(the real inequality in the paper's proof of the bound for singular values in terms of
traces; the constants $2$ and $2$ hold as stated). Applied to the square roots of the eigenvalues of
$M M^*$, for a complex $m \times n$ matrix $M$, this bounds the largest singular value of $M$
by the traces of $M M^*$ and $(M M^*)^3$, and hence bounds $\|M b\|^2$ for every vector $b$.

The proof of the real inequality uses the identity
$\sum_i y_i^3 - k \mu^3 = \sum_i (y_i - \mu)^2 (y_i + 2 \mu)$ for $y_i = x_i^2$ and
$\mu = (\sum_i y_i) / k$, in place of the paper's use of Hölder's inequality.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
-/

noncomputable section

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Matrix

/-- **A real inequality behind the trace bound.** Let $x_i \ge 0$, $i \in I$, be reals indexed
by a nonempty finite set of size $k$. Then for every index $i_0$,
$$x_{i_0} \le 2 \Big(\max\Big(0, \sum_i x_i^6 - \frac{(\sum_i x_i^2)^3}{k^2}\Big)\Big)^{1/6}
  + 2 \Big(\frac{\sum_i x_i^2}{k}\Big)^{1/2}.$$
This is the real inequality in the proof of the bound for singular values in terms of traces.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(proof of Lemma 4.2, (4.3))][guth2024largevalues]. -/
public theorem le_trace_combination {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (i₀ : ι) :
    x i₀ ≤ 2 * (max 0 (∑ i, x i ^ 6 - (∑ i, x i ^ 2) ^ 3 / (Fintype.card ι : ℝ) ^ 2)) ^
        ((1 : ℝ) / 6) + 2 * ((∑ i, x i ^ 2) / Fintype.card ι) ^ ((1 : ℝ) / 2) := by
  set k : ℝ := (Fintype.card ι : ℝ) with hk_def
  have hk : 0 < k := by rw [hk_def]; exact_mod_cast Fintype.card_pos
  set T := ∑ i, x i ^ 2 with hT
  set D := ∑ i, x i ^ 6 - T ^ 3 / k ^ 2 with hD
  set μ := T / k with hμ
  have hμ0 : 0 ≤ μ := div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) hk.le
  -- With `y i = x i ^ 2`, the excess `D` is `∑ (y i - μ) ^ 2 * (y i + 2 μ)`.
  have hid : D = ∑ i, (x i ^ 2 - μ) ^ 2 * (x i ^ 2 + 2 * μ) := by
    have h1 : ∀ i, (x i ^ 2 - μ) ^ 2 * (x i ^ 2 + 2 * μ) =
        x i ^ 6 - 3 * μ ^ 2 * x i ^ 2 + 2 * μ ^ 3 := fun i => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hT, ← hk_def, hD, hμ]
    field_simp
    ring
  have hterm : (x i₀ ^ 2 - μ) ^ 2 * (x i₀ ^ 2 + 2 * μ) ≤ D := by
    rw [hid]
    exact Finset.single_le_sum (f := fun i => (x i ^ 2 - μ) ^ 2 * (x i ^ 2 + 2 * μ))
      (fun i _ => by positivity) (Finset.mem_univ i₀)
  have hA : 0 ≤ 2 * (max 0 D) ^ ((1 : ℝ) / 6) := by positivity
  have hB : 0 ≤ 2 * μ ^ ((1 : ℝ) / 2) := by positivity
  by_cases h : x i₀ ^ 2 ≤ 4 * μ
  · -- A value at most twice the root mean square is bounded by the second term.
    have : x i₀ ≤ 2 * μ ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      have hs := Real.sq_sqrt hμ0
      have hs0 := Real.sqrt_nonneg μ
      nlinarith [hx i₀]
    linarith
  · -- Otherwise the single term at `i₀` already makes `D` large.
    replace h := not_le.mp h
    have h0 : 0 ≤ x i₀ / 2 := by linarith [hx i₀]
    have hD6 : (x i₀ / 2) ^ 6 ≤ max 0 D := by
      refine le_trans ?_ (le_trans hterm (le_max_right _ _))
      have hy : 0 ≤ x i₀ ^ 2 := sq_nonneg _
      have h3 : 3 * x i₀ ^ 2 / 4 ≤ x i₀ ^ 2 - μ := by linarith
      have h4 : (3 * x i₀ ^ 2 / 4) ^ 2 ≤ (x i₀ ^ 2 - μ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h3 2
      have h5 : x i₀ ^ 2 ≤ x i₀ ^ 2 + 2 * μ := by linarith
      have h6 : 0 ≤ x i₀ ^ 6 := by positivity
      calc (x i₀ / 2) ^ 6 = x i₀ ^ 6 / 64 := by ring
        _ ≤ 9 / 16 * x i₀ ^ 6 := by linarith
        _ = (3 * x i₀ ^ 2 / 4) ^ 2 * x i₀ ^ 2 := by ring
        _ ≤ (x i₀ ^ 2 - μ) ^ 2 * (x i₀ ^ 2 + 2 * μ) := mul_le_mul h4 h5 hy (sq_nonneg _)
    have h7 : x i₀ / 2 ≤ (max 0 D) ^ ((1 : ℝ) / 6) := by
      have := Real.rpow_le_rpow (by positivity) hD6 (by norm_num : (0 : ℝ) ≤ 1 / 6)
      have e : ((1 : ℝ) / 6) = ((6 : ℕ) : ℝ)⁻¹ := by norm_num
      rwa [e, Real.pow_rpow_inv_natCast h0 (by norm_num), ← e] at this
    linarith

-- Traces of powers of a Hermitian matrix are power sums of its eigenvalues.
private lemma re_trace_pow {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℂ}
    (hA : A.IsHermitian) (k : ℕ) : (A ^ k).trace.re = ∑ i, hA.eigenvalues i ^ k := by
  have h : (A ^ k).trace = ((∑ i, hA.eigenvalues i ^ k : ℝ) : ℂ) := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [← map_pow, Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self,
      one_mul, diagonal_pow, trace_diagonal]
    push_cast
    rfl
  rw [h, Complex.ofReal_re]

-- The squared norm of a complex vector as a dot product.
private lemma star_dotProduct_self_eq {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
    Complex.ofReal_sum, Complex.ofReal_pow]

-- The quadratic form of a Hermitian matrix is at most an upper bound for its eigenvalues
-- times the squared norm.
private lemma re_star_dotProduct_mulVec_le {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) {B : ℝ} (hB : ∀ i, hA.eigenvalues i ≤ B)
    (c : m → ℂ) : (star c ⬝ᵥ (A *ᵥ c)).re ≤ B * ∑ i, ‖c i‖ ^ 2 := by
  set U : Matrix m m ℂ := ↑hA.eigenvectorUnitary
  set w := star U *ᵥ c with hw_def
  have hw : star w = star c ᵥ* U := by
    rw [hw_def, star_mulVec, star_eq_conjTranspose, conjTranspose_conjTranspose]
  have h1 : star c ⬝ᵥ (A *ᵥ c) =
      star w ⬝ᵥ (diagonal (RCLike.ofReal ∘ hA.eigenvalues) *ᵥ w) := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hw]
  have h2 : star w ⬝ᵥ w = star c ⬝ᵥ c := by
    rw [hw, ← dotProduct_mulVec, mulVec_mulVec,
      Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2, one_mulVec]
  have h3 : star w ⬝ᵥ (diagonal (RCLike.ofReal ∘ hA.eigenvalues) *ᵥ w) =
      ((∑ i, hA.eigenvalues i * ‖w i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, mulVec_diagonal, Pi.star_apply, RCLike.ofReal_eq_complex_ofReal,
      Function.comp_apply,
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.conj_mul', Complex.star_def]
    ring
  have h4 : ∑ i, ‖w i‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
    rw [star_dotProduct_self_eq, star_dotProduct_self_eq] at h2
    exact_mod_cast h2
  rw [h1, h3, Complex.ofReal_re, ← h4, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hB i) (sq_nonneg _)

-- Every eigenvalue of a positive semidefinite matrix is bounded by the traces of the matrix
-- and of its cube.
private lemma eigenvalues_le_trace_bound {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) (hev0 : ∀ i, 0 ≤ hA.eigenvalues i) (i₀ : m) :
    hA.eigenvalues i₀ ≤ 8 * (max 0 ((A ^ 3).trace.re - A.trace.re ^ 3 /
      (Fintype.card m : ℝ) ^ 2)) ^ ((1 : ℝ) / 3) + 8 * A.trace.re / Fintype.card m := by
  obtain ⟨x, hx_def⟩ : ∃ x : m → ℝ, x = fun i => √(hA.eigenvalues i) := ⟨_, rfl⟩
  have hx : ∀ i, 0 ≤ x i := fun i => by rw [hx_def]; exact Real.sqrt_nonneg _
  have hx2 : ∀ i, x i ^ 2 = hA.eigenvalues i := fun i => by
    rw [hx_def]; exact Real.sq_sqrt (hev0 i)
  have h2 : ∑ i, x i ^ 2 = A.trace.re := by
    simp_rw [hx2]
    simpa using (re_trace_pow hA 1).symm
  have h6 : ∑ i, x i ^ 6 = (A ^ 3).trace.re := by
    have : ∀ i, x i ^ 6 = hA.eigenvalues i ^ 3 := fun i => by rw [← hx2]; ring
    simp_rw [this]
    rw [re_trace_pow hA 3]
  have key := le_trace_combination x hx i₀
  rw [h6, h2] at key
  set D := max 0 ((A ^ 3).trace.re - A.trace.re ^ 3 / (Fintype.card m : ℝ) ^ 2)
  set a := D ^ ((1 : ℝ) / 6) with ha
  have hT0 : 0 ≤ A.trace.re / Fintype.card m := by
    rw [← h2]; positivity
  set t := (A.trace.re / Fintype.card m) ^ ((1 : ℝ) / 2) with ht
  have ha2 : a ^ 2 = D ^ ((1 : ℝ) / 3) := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul (le_max_left _ _)]
    congr 1
    norm_num
  have ht2 : t ^ 2 = A.trace.re / Fintype.card m := by
    rw [ht, ← Real.sqrt_eq_rpow, Real.sq_sqrt hT0]
  have ha0 : 0 ≤ a := by positivity
  have ht0 : 0 ≤ t := by positivity
  calc hA.eigenvalues i₀ = x i₀ ^ 2 := (hx2 i₀).symm
    _ ≤ (2 * a + 2 * t) ^ 2 := pow_le_pow_left₀ (hx i₀) key 2
    _ ≤ 8 * a ^ 2 + 8 * t ^ 2 := by nlinarith [sq_nonneg (a - t)]
    _ = _ := by rw [ha2, ht2]; ring

/-- **Large values controlled by traces.** Let $M$ be a complex $m \times n$ matrix with
$m \ge 1$ rows and let $b$ be a complex vector of length $n$. Then
$$\|M b\|^2 \le \Big(8 \Big(\max\Big(0, \operatorname{tr}((M M^*)^3)
  - \frac{\operatorname{tr}(M M^*)^3}{m^2}\Big)\Big)^{1/3}
  + \frac{8 \operatorname{tr}(M M^*)}{m}\Big) \|b\|^2.$$
This combines two steps of Section 4 of Guth and Maynard: $\|M b\|^2$ is at most the
squared largest singular value of $M$ times $\|b\|^2$, and that singular value is bounded by
the traces of $M M^*$ and $(M M^*)^3$.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Lemmas 4.1 and 4.2 and their proofs)][guth2024largevalues]. -/
public theorem sum_norm_sq_mulVec_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [Nonempty m] (M : Matrix m n ℂ) (b : n → ℂ) :
    ∑ i, ‖(M *ᵥ b) i‖ ^ 2 ≤
      (8 * (max 0 (((M * M.conjTranspose) ^ 3).trace.re - (M * M.conjTranspose).trace.re ^ 3 /
          (Fintype.card m : ℝ) ^ 2)) ^ ((1 : ℝ) / 3)
        + 8 * (M * M.conjTranspose).trace.re / Fintype.card m) * ∑ j, ‖b j‖ ^ 2 := by
  set A := M * M.conjTranspose
  have hA : A.IsHermitian := isHermitian_mul_conjTranspose_self M
  have hev0 : ∀ i, 0 ≤ hA.eigenvalues i := eigenvalues_self_mul_conjTranspose_nonneg M
  have hev := eigenvalues_le_trace_bound hA hev0
  set B := 8 * (max 0 ((A ^ 3).trace.re - A.trace.re ^ 3 / (Fintype.card m : ℝ) ^ 2)) ^
    ((1 : ℝ) / 3) + 8 * A.trace.re / Fintype.card m
  have hB0 : 0 ≤ B := (hev0 (Classical.arbitrary m)).trans (hev _)
  set c := M *ᵥ b
  set u := M.conjTranspose *ᵥ c with hu_def
  have hu : star u = star c ᵥ* M := by
    rw [hu_def, star_mulVec, conjTranspose_conjTranspose]
  have e1 : star c ⬝ᵥ c = star u ⬝ᵥ b := by
    rw [hu, ← dotProduct_mulVec]
  have e2 : star u ⬝ᵥ u = star c ⬝ᵥ (A *ᵥ c) := by
    rw [hu, ← dotProduct_mulVec, mulVec_mulVec]
  have hSu : ∑ i, ‖u i‖ ^ 2 ≤ B * ∑ i, ‖c i‖ ^ 2 := by
    have := re_star_dotProduct_mulVec_le hA hev c
    rwa [← e2, star_dotProduct_self_eq, Complex.ofReal_re] at this
  have hSc0 : 0 ≤ ∑ i, ‖c i‖ ^ 2 := by positivity
  have hSb0 : 0 ≤ ∑ j, ‖b j‖ ^ 2 := by positivity
  -- Cauchy–Schwarz: `‖c‖ ^ 2 = ⟨u, b⟩ ≤ ‖u‖ ‖b‖`.
  have hCS : (∑ i, ‖c i‖ ^ 2) ^ 2 ≤ (∑ i, ‖u i‖ ^ 2) * ∑ j, ‖b j‖ ^ 2 := by
    have h := congrArg norm e1
    rw [star_dotProduct_self_eq, Complex.norm_real, Real.norm_of_nonneg hSc0] at h
    have h1 : ‖star u ⬝ᵥ b‖ ≤ ∑ i, ‖u i‖ * ‖b i‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      simp
    calc (∑ i, ‖c i‖ ^ 2) ^ 2 ≤ (∑ i, ‖u i‖ * ‖b i‖) ^ 2 :=
          pow_le_pow_left₀ hSc0 (h ▸ h1) 2
      _ ≤ (∑ i, ‖u i‖ ^ 2) * ∑ j, ‖b j‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ (fun i => ‖u i‖) (fun i => ‖b i‖)
  rcases hSc0.eq_or_lt with h0 | hpos
  · rw [← h0]
    exact mul_nonneg hB0 hSb0
  · have : (∑ i, ‖c i‖ ^ 2) * (∑ i, ‖c i‖ ^ 2) ≤
        (∑ i, ‖c i‖ ^ 2) * (B * ∑ j, ‖b j‖ ^ 2) := by
      nlinarith
    exact le_of_mul_le_mul_left this hpos

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
