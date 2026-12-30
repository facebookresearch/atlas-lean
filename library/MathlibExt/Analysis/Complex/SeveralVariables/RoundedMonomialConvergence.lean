/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.SeveralVariables.RoundedMonomialDomain
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Pointwise convergence of the rounded monomial series

The interior theorem gives absolute convergence on the strict sublevel set. Outside it,
rounding the exponents changes the geometric comparison by at most a fixed factor, so the
terms cannot tend to zero, even on the boundary.
-/

public section

open Filter Topology

namespace MathlibExt.SeveralComplexVariables

-- An upper bound for the unrounded factor that also works when the coordinate vanishes.
private theorem rpow_le_ceil_mul_max_inv {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ y ≤ x ^ ⌈y⌉₊ * max 1 x⁻¹ := by
  rcases hx.eq_or_lt with rfl | hx'
  · rcases hy.eq_or_lt with rfl | hy'
    · simp
    · rw [Real.zero_rpow hy'.ne']
      positivity
  rcases le_total 1 x with h | h
  · refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (le_max_left _ _))
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h (Nat.le_ceil _)
  · rw [max_eq_right ((one_le_inv₀ hx').2 h), ← div_eq_mul_inv, le_div_iff₀ hx',
      ← Real.rpow_add_one hx'.ne', ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hx' h (Nat.ceil_lt_add_one hy).le

/-- **Convergence of the rounded monomial series.** For `n` nonnegative real weights `α`, a
real number `β` and a point `z` of complex `n`-space, the series with terms
$e^{-k\beta}\prod_j z_j^{\lceil k\alpha_j\rceil}$ for integers $k \ge 0$ converges absolutely
exactly when $\prod_j |z_j|^{\alpha_j} < e^\beta$. If the product is at least $e^\beta$, the
ordinary complex partial sums have no finite limit. A zeroth power is one even at zero, in
both products.

Source: [J. Lebl, *Tasty Bits of Several Complex Variables* (v4.5, §2.6, Exercises 2.6.19
and 2.6.17, p. 102)][lebl2026scv]. -/
theorem roundedMonomial_convergence {n : ℕ} (α : Fin n → ℝ) (hα : ∀ j, 0 ≤ α j)
    (β : ℝ) (z : Fin n → ℂ) :
    let f := fun k : ℕ => (Real.exp (-(k * β)) : ℂ) * ∏ j, z j ^ ⌈(k : ℝ) * α j⌉₊
    (Summable (fun k => ‖f k‖) ↔ ∏ j, ‖z j‖ ^ α j < Real.exp β) ∧
      (Real.exp β ≤ ∏ j, ‖z j‖ ^ α j →
        ¬ ∃ s : ℂ, Tendsto (fun N => ∑ k ∈ Finset.range N, f k) atTop (𝓝 s)) := by
  intro f
  have diverges (h : Real.exp β ≤ ∏ j, ‖z j‖ ^ α j) :
      ¬ ∃ s : ℂ, Tendsto (fun N => ∑ k ∈ Finset.range N, f k) atTop (𝓝 s) := by
    rintro ⟨s, hs⟩
    have hzero : Tendsto f atTop (𝓝 0) := by
      simpa [Function.comp_def, Finset.sum_range_succ] using
        (hs.comp (tendsto_add_atTop_nat 1)).sub hs
    have hratio : 1 ≤ Real.exp (-β) * ∏ j, ‖z j‖ ^ α j := by
      rwa [Real.exp_neg, ← div_eq_inv_mul, one_le_div (Real.exp_pos _)]
    have bound (k : ℕ) : 1 ≤ ‖f k‖ * ∏ j, max 1 (‖z j‖⁻¹) := by
      refine (one_le_pow₀ (n := k) hratio).trans ?_
      simp only [f, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        norm_prod, norm_pow, ← mul_neg, Real.exp_nat_mul, mul_pow]
      rw [mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
      gcongr with j
      rw [← Real.rpow_mul_natCast (norm_nonneg _), mul_comm (α j)]
      exact rpow_le_ceil_mul_max_inv (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hα j))
    have := ge_of_tendsto (hzero.norm.mul_const _) (Eventually.of_forall bound)
    rw [norm_zero, zero_mul] at this
    exact zero_lt_one.not_ge this
  refine ⟨⟨fun hs => lt_of_not_ge fun h => diverges h ⟨_, hs.of_norm.hasSum.tendsto_sum_nat⟩,
    ?_⟩, diverges⟩
  intro hz
  change z ∈ {w : Fin n → ℂ | ∏ j, ‖w j‖ ^ α j < Real.exp β} at hz
  rw [← interior_setOf_orderedHasSum_norm_roundedMonomial α hα β] at hz
  obtain ⟨s, hs⟩ := interior_subset hz
  exact ⟨s, (hasSum_iff_tendsto_nat_of_nonneg (fun k => norm_nonneg (f k)) s).2 hs⟩

end MathlibExt.SeveralComplexVariables
