/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZetaTwelfthMoment.Shift
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Summing the displaced correlations

Near the diagonal in the shift variable we sum reciprocal square roots. For the remaining
shifts the separation estimate reduces the sum to a harmonic sum.
-/

noncomputable section

namespace MetaMathlibExt.ZetaTwelfthMoment

open Finset Real
open scoped SchwartzMap

private lemma roots (N : ℕ) :
    ∑ n ∈ Icc 1 N, 1 / √(n : ℝ) ≤ 2 * √(N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega)]
    have h := Real.sq_sqrt (show 0 ≤ (N : ℝ) by positivity)
    have h' := Real.sq_sqrt (show 0 ≤ (↑(N + 1 : ℕ) : ℝ) by positivity)
    have hs := sq_nonneg (√(↑(N + 1 : ℕ) : ℝ) - √(N : ℝ))
    refine (add_le_add_left ih _).trans ?_
    rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
    push_cast at *
    nlinarith only [h, h', hs]

private lemma shifted_root_sum {D X T : ℝ} (hT : 0 < T) (hX : 0 < X) (hD : 0 ≤ D) :
    ∑ n ∈ Icc 1 ⌊40 * X * D / T⌋₊, 1 / √(T * n) ≤ 14 * √(X * D) / T := by
  simp_rw [Real.sqrt_mul hT.le, ← div_div, div_right_comm (1 : ℝ) (√T)]
  rw [← Finset.sum_div]
  refine (div_le_div_of_nonneg_right (roots _) (by positivity)).trans ?_
  have hfloor := Nat.floor_le (show 0 ≤ 40 * X * D / T by positivity)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt hfloor) (by norm_num : (0 : ℝ) ≤ 2)) (by positivity : 0 ≤ √T)).trans ?_
  rw [Real.sqrt_div (by positivity), mul_assoc 40 X D,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 40), ← mul_div_assoc, div_div,
    Real.mul_self_sqrt hT.le]
  have h40 : √(40 : ℝ) ≤ 7 := by rw [Real.sqrt_le_iff]; norm_num
  apply div_le_div_of_nonneg_right _ hT.le
  nlinarith [Real.sqrt_nonneg (X * D)]

/-- Nonzero integer modes of absolute value at most `N`, with both signs included. -/
@[expose] public def modes (N : ℕ) : Finset ℤ :=
  (Icc 1 N).image (fun n : ℕ ↦ (n : ℤ)) ∪ (Icc 1 N).image (fun n : ℕ ↦ -(n : ℤ))

/-- An integer belongs to `modes N` exactly when it is nonzero and has magnitude at
most `N`. -/
public lemma mem_modes {N : ℕ} {m : ℤ} : m ∈ modes N ↔ m ≠ 0 ∧ m.natAbs ≤ N := by
  simp only [modes, mem_union, mem_image, mem_Icc]
  constructor
  · rintro (⟨n, h, rfl⟩ | ⟨n, h, rfl⟩) <;> omega
  · intro hm
    rcases le_total 0 m with h | h
    · exact Or.inl ⟨m.natAbs, by omega, by omega⟩
    · exact Or.inr ⟨m.natAbs, by omega, by omega⟩

/-- For a function on the integers valued in an additive commutative monoid, the sum
over `modes N` is the sum over `1 ≤ i ≤ N` of `f i` plus the sum over that range of `f (-i)`. -/
public lemma sum_modes {E : Type*} [AddCommMonoid E] (N : ℕ) (f : ℤ → E) :
    ∑ m ∈ modes N, f m = ∑ i ∈ Icc 1 N, f i + ∑ i ∈ Icc 1 N, f (-i) := by
  unfold modes
  rw [sum_union]
  · have hp : Function.Injective (fun n : ℕ ↦ (n : ℤ)) := by
      intro i j h
      change (i : ℤ) = j at h
      exact_mod_cast h
    have hn : Function.Injective (fun n : ℕ ↦ -(n : ℤ)) := by
      intro i j h
      exact hp (neg_injective h)
    rw [sum_image hp.injOn, sum_image hn.injOn]
  · rw [disjoint_left]
    intro m ha hb
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    obtain ⟨j, hj, h⟩ := mem_image.mp hb
    simp only [mem_Icc] at hi hj
    omega

private lemma positive_shifts {T X D C : ℝ} (hT : 0 < T) (hX : 1 ≤ X) (hD : 0 ≤ D)
    (hC : 0 < C) (f : ℕ → ℝ)
    (hsmall : ∀ n : ℕ, 1 ≤ n → f n ≤ C / √(T * n))
    (hlarge : ∀ n : ℕ, 1 ≤ n → 40 * X * D / T < n → f n ≤ C * X / (T * n)) :
    ∑ n ∈ Icc 1 ⌊3 * X⌋₊, f n ≤
      C * (14 * √(X * D) / T) + C * X / T * (1 + log (3 * X)) := by
  have hx := zero_lt_one.trans_le hX
  let N := ⌊3 * X⌋₊
  let b := 40 * X * D / T
  rw [← sum_filter_add_sum_filter_not (Icc 1 N) (fun n ↦ (n : ℝ) ≤ b) f]
  apply add_le_add
  · refine (sum_le_sum fun n hn ↦ hsmall n (mem_Icc.mp (mem_filter.mp hn).1).1).trans ?_
    refine (sum_le_sum_of_subset_of_nonneg (t := Icc 1 ⌊b⌋₊) ?_
      (fun _ _ _ ↦ by positivity)).trans ?_
    · intro n hn
      obtain ⟨h, h'⟩ := mem_filter.mp hn
      exact mem_Icc.mpr ⟨(mem_Icc.mp h).1, Nat.le_floor h'⟩
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left (shifted_root_sum hT hx hD) hC.le)
    rw [mul_sum]
    exact sum_congr rfl fun n _ ↦ (mul_one_div C _).symm
  · refine (sum_le_sum fun n hn ↦ hlarge n (mem_Icc.mp (mem_filter.mp hn).1).1
      (lt_of_not_ge (mem_filter.mp hn).2)).trans ?_
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ by positivity)).trans ?_
    have hn : 0 < N := Nat.floor_pos.mpr (by linarith)
    have hh : ∑ n ∈ Icc 1 N, (n : ℝ)⁻¹ ≤ 1 + log (3 * X) := by
      have hl := Real.log_le_log (by exact_mod_cast hn : 0 < (N : ℝ))
        (Nat.floor_le (by positivity : 0 ≤ 3 * X))
      simpa [harmonic_eq_sum_Icc] using (harmonic_le_one_add_log N).trans (add_le_add_right hl 1)
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ C * X / T))
    rw [mul_sum]
    exact sum_congr rfl fun n _ ↦ by rw [← div_div, div_eq_mul_inv _ (n : ℝ)]

/-- **Sum over nonzero displacements.** For each Schwartz function `A` there exists `C > 0`
such that for `T > 0`, `X ≥ 1`, `0 ≤ G/X ≤ 2` and heights `t ≥ T/2` and `s` with `|s - t| ≤ D`,
the sum of absolute correlations over nonzero integer displacements of size at most `3X`
is at most `C (X (1 + log (3X)) + √(XD))/T`. -/
public theorem sum_correlation_le (A : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ T X G t s D : ℝ, 0 < T → T / 2 ≤ t → 1 ≤ X →
      G / X ∈ Set.Icc (0 : ℝ) 2 → |s - t| ≤ D →
      ∑ n ∈ modes ⌊3 * X⌋₊, ‖correlation A X G t s n‖ ≤
        C * (X * (1 + log (3 * X)) + √(X * D)) / T := by
  obtain ⟨C, hC, hc⟩ := correlation_bounds A
  refine ⟨28 * C, by positivity, ?_⟩
  intro T X G t s D hT ht hX hg hD
  have hx := zero_lt_one.trans_le hX
  have hd := (abs_nonneg _).trans hD
  have h (f : ℕ → ℤ) (hf : ∀ n, |(f n : ℝ)| = n) :
      ∑ n ∈ Icc 1 ⌊3 * X⌋₊, ‖correlation A X G t s (f n)‖ ≤
        C * (14 * √(X * D) / T) + C * X / T * (1 + log (3 * X)) := by
    have hn (n : ℕ) (h : 1 ≤ n) : (f n : ℝ) ≠ 0 :=
      abs_pos.mp (by rw [hf]; exact_mod_cast h)
    apply positive_shifts hT hX hd hC
    · intro n h
      simpa only [hf] using (hc T X G t s (f n) hT ht hX hg).2.2.1 (hn n h)
    · intro n h hlt
      have he : 40 * X * |s - t| / T < |(f n : ℝ)| := by
        rw [hf]
        exact lt_of_le_of_lt (by gcongr) hlt
      simpa only [hf] using (hc T X G t s (f n) hT ht hX hg).2.2.2 (hn n h) he
  rw [sum_modes]
  refine (add_le_add (h (fun n ↦ n) (by simp)) (h (fun n ↦ -n) (by simp))).trans ?_
  have hl := Real.log_nonneg (show 1 ≤ 3 * X by linarith)
  field_simp
  rw [mul_comm 3 X] at hl
  linarith only [show 0 ≤ X * (1 + log (X * 3)) by positivity]

end MetaMathlibExt.ZetaTwelfthMoment
