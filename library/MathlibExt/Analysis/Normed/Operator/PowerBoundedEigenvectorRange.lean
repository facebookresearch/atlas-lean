/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Module.Submodule.Range

/-!
# Unimodular eigenvectors of power-bounded operators avoid the range

Let `T` be a linear operator on a complex normed space whose orbits `T^[n] y` are bounded. If
`T x = z • x` with `‖z‖ = 1` and `x` lies in the range of `T - z`, then `x = 0`. (Writing
`x = (T - z) w`, the iterates satisfy `T^[n] w = z^n w + n z^(n-1) x`, which is unbounded unless `x = 0`.)

## Main declarations

* `LinearMap.eq_zero_of_mem_range_sub_smul_of_bounded_orbits`
-/

@[expose] public section

namespace LinearMap

/-- For a linear map `T` with bounded orbits, an eigenvector `x` for an eigenvalue `z` with `‖z‖ = 1`
that lies in the range of `T - z • id` is zero. -/
theorem eq_zero_of_mem_range_sub_smul_of_bounded_orbits
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →ₗ[ℂ] E)
    (hpower : ∀ y : E, ∃ C : ℝ, ∀ n : ℕ, ‖(T^[n]) y‖ ≤ C) :
    ∀ z : ℂ, ‖z‖ = 1 →
      ∀ x : E, T x = z • x →
        x ∈ LinearMap.range (T - z • LinearMap.id) → x = 0 := by
  intro z hz x hx hrange
  rcases hrange with ⟨y, hy⟩
  have hy' : T y = z • y + x := by
    have h : T y - z • y = x := by
      simpa only [LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply] using hy
    rw [← h]
    abel
  have horbit : ∀ n : ℕ,
      (T^[n + 1]) y =
        z ^ (n + 1) • y + (((n + 1 : ℕ) : ℂ) * z ^ n) • x := by
    intro n
    induction n with
    | zero =>
        simpa [Function.iterate_succ_apply] using hy'
    | succ n ih =>
        rw [Function.iterate_succ_apply', ih]
        simp only [map_add, map_smul, hy', hx, smul_add, smul_smul,
          pow_succ, Nat.cast_add, Nat.cast_one]
        module
  rcases hpower y with ⟨C, hC⟩
  by_contra hzero
  have hxnorm : ‖x‖ > 0 := norm_pos_iff.mpr hzero
  have hbound : ∀ n : ℕ,
      ((n + 1 : ℕ) : ℝ) * ‖x‖ ≤ C + ‖y‖ := by
    intro n
    calc
      ((n + 1 : ℕ) : ℝ) * ‖x‖ =
          ‖((((n + 1 : ℕ) : ℂ) * z ^ n) • x)‖ := by
            rw [norm_smul, norm_mul, Complex.norm_natCast, norm_pow, hz,
              one_pow, mul_one]
      _ = ‖(T^[n + 1]) y - z ^ (n + 1) • y‖ := by
            rw [horbit n]
            simp only [add_sub_cancel_left]
      _ ≤ ‖(T^[n + 1]) y‖ + ‖z ^ (n + 1) • y‖ :=
            norm_sub_le _ _
      _ ≤ C + ‖y‖ := by
            apply add_le_add (hC (n + 1))
            simp [norm_smul, norm_pow, hz]
  obtain ⟨n, hn⟩ := exists_nat_gt ((C + ‖y‖) / ‖x‖)
  have hlarge : (n : ℝ) * ‖x‖ > C + ‖y‖ := by
    exact (div_lt_iff₀ hxnorm).mp hn
  have hnle :
      (n : ℝ) * ‖x‖ ≤ ((n + 1 : ℕ) : ℝ) * ‖x‖ := by
    apply mul_le_mul_of_nonneg_right
    · exact_mod_cast Nat.le_succ n
    · exact norm_nonneg x
  exact (not_lt_of_ge (hbound n)) (lt_of_lt_of_le hlarge hnle)

end LinearMap
