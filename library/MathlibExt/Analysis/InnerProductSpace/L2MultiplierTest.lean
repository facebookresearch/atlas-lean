/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Square-summability of positive real multipliers

Let $a:\mathbb N\to(0,\infty)$. Suppose that for every square-summable $b:\mathbb N\to\mathbb R$,
the sequence $(a(n)|b(n)|)_{n\in\mathbb N}$ is summable. Then $a$ is square-summable. The proof
uses the uniform boundedness principle.
-/

public section

open Finset

namespace L2MultiplierTest

/-- For a real sequence $a$ indexed by $\mathbb N$ and a cutoff $N\in\mathbb N$, the truncation in
real $\ell^2$ agrees with $a$ at indices below $N$ and is zero elsewhere (by `trunc_apply`). -/
private noncomputable def trunc (a : ℕ → ℝ) (N : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ∑ n ∈ range N, lp.single 2 n (a n)

private theorem trunc_apply (a : ℕ → ℝ) (N k : ℕ) :
    trunc a N k = if k < N then a k else 0 := by
  classical
  simp only [trunc, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_single]
  by_cases hk : k < N
  · rw [Finset.sum_eq_single_of_mem k (mem_range.mpr hk) fun n _ hn ↦ by
      simp [Ne.symm hn]]
    simp [hk]
  · rw [Finset.sum_eq_zero fun n hn ↦ by
      have : k ≠ n := fun h ↦ hk (h ▸ mem_range.mp hn)
      simp [this]]
    simp [hk]

private theorem inner_trunc (a : ℕ → ℝ) (N : ℕ) (b : lp (fun _ : ℕ ↦ ℝ) 2) :
    inner ℝ (trunc a N) b = ∑ n ∈ range N, a n * b n := by
  classical
  simp only [trunc, sum_inner, lp.inner_single_left, real_inner_eq_re_inner, RCLike.re_to_real]
  refine sum_congr rfl fun n _ ↦ ?_
  simp [mul_comm]

private theorem norm_trunc_sq (a : ℕ → ℝ) (N : ℕ) :
    ‖trunc a N‖ ^ 2 = ∑ n ∈ range N, a n ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_trunc]
  refine sum_congr rfl fun n hn ↦ ?_
  rw [trunc_apply]
  simp [mem_range.mp hn, sq]

/-- **A square-summability test for real sequences.** Let $a:\mathbb N\to\mathbb R$.
Suppose that for every square-summable $b:\mathbb N\to\mathbb R$, the sequence
$(a(n)|b(n)|)_{n\in\mathbb N}$ is summable. Then $a$ is square-summable. No sign condition on
$a$ is needed: summability of $(a(n)|b(n)|)$ gives summability of $(|a(n)||b(n)|)$.

Source: proved here. See also R. F. Bass, *Real Analysis for Graduate Students*, v5.0, Exercise
19.6, p. 215, hint p. 452 (not read; unverified). -/
theorem summable_sq_of_forall_summable_mul_abs {a : ℕ → ℝ}
    (h : ∀ b : ℕ → ℝ, Summable (fun n ↦ b n ^ 2) → Summable fun n ↦ a n * |b n|) :
    Summable fun n ↦ a n ^ 2 := by
  -- pointwise bounds for the functionals `⟪trunc a N, ·⟫`
  have hpt : ∀ b : lp (fun _ : ℕ ↦ ℝ) 2, ∃ C, ∀ N, ‖innerSL ℝ (trunc a N) b‖ ≤ C := by
    intro b
    have hb : Summable fun n ↦ (b n) ^ 2 := by
      have := (memℓp_gen_iff (p := 2) (by norm_num)).mp (lp.memℓp b)
      simpa [Real.norm_eq_abs, sq_abs] using this
    have hs : Summable fun n ↦ |a n| * |b n| := by
      simpa only [abs_mul, abs_abs] using (h (fun n ↦ b n) hb).abs
    refine ⟨∑' n, |a n| * |b n|, fun N ↦ ?_⟩
    rw [innerSL_apply_apply, inner_trunc, Real.norm_eq_abs]
    calc |∑ n ∈ range N, a n * b n| ≤ ∑ n ∈ range N, |a n * b n| := abs_sum_le_sum_abs _ _
      _ = ∑ n ∈ range N, |a n| * |b n| := by
          refine sum_congr rfl fun n _ ↦ ?_; rw [abs_mul]
      _ ≤ ∑' n, |a n| * |b n| :=
          hs.sum_le_tsum _ fun n _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  obtain ⟨C, hC⟩ := banach_steinhaus hpt
  -- hence the partial sums of `a n ^ 2` are bounded by `C ^ 2`
  refine summable_of_sum_range_le (c := C ^ 2) (fun n ↦ sq_nonneg _) fun N ↦ ?_
  rw [← norm_trunc_sq, ← innerSL_apply_norm (𝕜 := ℝ)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hC N) 2

end L2MultiplierTest
