/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import MathlibExt.NumberTheory.BoundedTernary.PartialSeries
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import MathlibExt.NumberTheory.DirichletAbelSeries
import MathlibExt.NumberTheory.LSeries.Burgess.Completion
import MathlibExt.NumberTheory.MonotoneCharacterSums
import MathlibExt.NumberTheory.PrimeCounting.Uniform.CharacterDisk
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith

/-!
# Dirichlet series of nonprincipal real characters

For a nonprincipal Dirichlet character of positive level `q` with values in `{0,1,-1}`,
the continued L-function is real on the positive real axis. The prefix sums have
absolute value at most `q`, and for a primitive character also at most `√q (1 + log q)`.
At each real `s > 0`, a prefix sum bound `Q` gives a truncation error of at most
`2Q (M+1)^(-s)` after `M` terms.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.BoundedTernary

open Finset Real DirichletCharacter Filter
open scoped Topology

/-- A nonprincipal complex Dirichlet character of positive level, taking values
only in `{0,1,-1}`. -/
structure SignCharacter where
  /-- The level. -/
  q : ℕ
  /-- The level is positive. -/
  pos : 0 < q
  /-- The underlying Dirichlet character. -/
  χ : DirichletCharacter ℂ q
  /-- The character is nonprincipal. -/
  ne : χ ≠ 1
  /-- All character values are zero or signs. -/
  quad : χ.IsQuadratic

namespace SignCharacter

variable (ψ : SignCharacter)

/-- Every sign character has nonzero level because its level is positive. -/
instance instNeZeroLevel : NeZero ψ.q := ⟨ψ.pos.ne'⟩

/-- Real part of the character at a natural number. -/
noncomputable def value (m : ℕ) : ℝ := (ψ.χ m).re

/-- Real part of the continued L-function on the real axis. -/
noncomputable def L (s : ℝ) : ℝ := (ψ.χ.LFunction s).re

/-- Casting the value to the complex numbers recovers the original character. -/
theorem coe_value (m : ℕ) : (ψ.value m : ℂ) = ψ.χ m := by
  unfold value
  rcases ψ.quad m with h | h | h <;> simp [h]

/-- The value is zero or a sign. -/
theorem values (m : ℕ) : ψ.value m = 0 ∨ ψ.value m = 1 ∨ ψ.value m = -1 := by
  unfold value
  rcases ψ.quad m with h | h | h <;> simp [h]

/-- The absolute value of the character is at most one. -/
theorem abs_value (m : ℕ) : |ψ.value m| ≤ 1 := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ψ.coe_value]
  exact ψ.χ.norm_le_one _

/-- The value at one is one. -/
theorem value_one : ψ.value 1 = 1 := by simp [value]

/-- Complete multiplicativity on the natural numbers. -/
theorem value_mul (m n : ℕ) : ψ.value (m * n) = ψ.value m * ψ.value n := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, ψ.coe_value, ψ.coe_value, ψ.coe_value, Nat.cast_mul, map_mul]

private lemma prefix_norm (N : ℕ) : |∑ m ∈ Icc 1 N, ψ.value m| =
    ‖∑ m ∈ Ioc 0 N, ψ.χ m‖ := by
  have h : Icc 1 N = Ioc 0 N := Icc_succ_left_eq_Ioc 0 N
  rw [h, ← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sum]
  simp_rw [ψ.coe_value]

/-- Prefix sums of the character are bounded by its level, by
`DirichletCharacter.norm_sum_monotone_weights` with constant weight one. -/
theorem bounded : BoundedSums ψ.value ψ.q := by
  intro N
  rw [ψ.prefix_norm, ← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range]
  cases N with
  | zero => simp
  | succ N =>
    simpa [Nat.add_comm] using
      DirichletCharacter.norm_sum_monotone_weights ψ.ne (fun _ => 1) 1 N
        (Or.inl (monotone_const.monotoneOn _))

/-- For a primitive sign character of level `q`, the absolute value of each prefix sum is
at most `√q (1 + log q)`. -/
theorem bounded_of_primitive (h : ψ.χ.IsPrimitive) :
    BoundedSums ψ.value (√ψ.q * (1 + log ψ.q)) := by
  intro N
  rw [ψ.prefix_norm, ← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range]
  simpa using h.norm_interval_le ψ.ne 1 N

/-- The real part of the L-function is continuous on the real axis. -/
theorem continuous_L : Continuous ψ.L :=
  Complex.continuous_re.comp ((differentiable_LFunction ψ.ne).continuous.comp
    Complex.continuous_ofReal)

private lemma hasSum {s : ℝ} (hs : 0 < s) :
    HasSum (fun i => (abelTerm ψ.value s i : ℂ)) (ψ.χ.LFunction s) := by
  have h := MathlibExt.NumberTheory.dirichlet_abel_series ψ.χ ψ.ne s (by simpa)
  simpa only [abelTerm, Complex.ofReal_mul, Complex.ofReal_sum, coe_value, Complex.ofReal_sub,
    Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast, Complex.ofReal_neg] using h

private theorem coe_L {s : ℝ} (hs : 0 < s) : (ψ.L s : ℂ) = ψ.χ.LFunction s := by
  apply Complex.conj_eq_iff_re.mp
  simpa using (LFunction_conj_of_sq_eq_one ψ.ne ψ.quad.sq_eq_one (s := s) (by simpa)).symm

/-- The real value at one is nonzero. -/
theorem L_one_ne : ψ.L 1 ≠ 0 := by
  intro h
  have h' := ψ.coe_L zero_lt_one
  rw [h, Complex.ofReal_zero, Complex.ofReal_one] at h'
  exact LFunction_apply_one_ne_zero ψ.ne h'.symm

/-- For `s > 0`, if all prefix sums have absolute value at most `Q`, truncation
after `M` terms gives an error at most `2Q (M+1)^(-s)`. -/
theorem remainder {Q s : ℝ} (h : BoundedSums ψ.value Q) (hs : 0 < s) (M : ℕ) :
    |ψ.L s - series ψ.value s M| ≤ 2 * Q * ((M+1 : ℕ) : ℝ) ^ (-s) := by
  have h₀ : 0 ≤ Q := (abs_nonneg _).trans (h 0)
  have ha : Tendsto (fun N => ∑ i ∈ range N, abelTerm ψ.value s i) atTop (𝓝 (ψ.L s)) :=
    ((ψ.hasSum hs).map Complex.reCLM Complex.continuous_re).tendsto_sum_nat
  apply le_of_tendsto ((ha.sub_const (series ψ.value s M)).abs)
  filter_upwards [eventually_ge_atTop M] with N hn
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ Q * ((N+1 : ℕ) : ℝ) ^ (-s))).trans
    (h.abel_bound hs.le hn)

/-- The absolute value of `L(s)` is at most twice the level for `s > 0`. -/
theorem abs_L {s : ℝ} (hs : 0 < s) : |ψ.L s| ≤ 2 * ψ.q := by
  simpa [series] using ψ.remainder ψ.bounded hs 0

/-- The absolute value at one is at most `3 + log q`. -/
theorem abs_L_one : |ψ.L 1| ≤ 3 + log ψ.q := by
  have h : |series ψ.value 1 ψ.q| ≤ 1 + log ψ.q := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (harmonic_le_one_add_log ψ.q))
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    apply sum_le_sum
    intro i _
    rw [abs_mul, Real.rpow_neg_one, abs_of_nonneg (by positivity : 0 ≤ (i : ℝ)⁻¹),
      Rat.cast_inv, Rat.cast_natCast]
    exact mul_le_of_le_one_left (by positivity) (ψ.abs_value _)
  have h' : |ψ.L 1 - series ψ.value 1 ψ.q| ≤ 2 := by
    refine (ψ.remainder ψ.bounded zero_lt_one ψ.q).trans ?_
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    push_cast
    linarith
  linarith [abs_sub_abs_le_abs_sub (ψ.L 1) (series ψ.value 1 ψ.q)]

end SignCharacter
end MathlibExt.NumberTheory.BoundedTernary
