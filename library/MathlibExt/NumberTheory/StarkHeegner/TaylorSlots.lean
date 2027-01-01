/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.StarkHeegner.MinorArithmetic
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The degree gain in the determinant expansion

In every surviving term, a Taylor degree less than the number of rows is used at most once.
The last slot, which contains the entire remainder, may be used any number of times.
-/

namespace MetaMathlibExt.StarkHeegner

open Finset Matrix

private lemma degree_sum {I : Type*} [Fintype I] (f : I → Fin (Fintype.card I + 1))
    (hi : Set.InjOn (fun i ↦ (f i).val) {i | (f i).val < Fintype.card I}) :
    (∑ j ∈ range (Fintype.card I), j) ≤ ∑ i, (f i).val := by
  classical
  let N := Fintype.card I
  let d := fun i ↦ (f i).val
  let s := univ.filter (fun i ↦ d i < N)
  have hdeg (i) : d i ≤ N := Nat.le_of_lt_succ (f i).isLt
  have hinj : Set.InjOn d (s : Set I) := fun x hx y hy h ↦
    hi (mem_filter.mp hx).2 (mem_filter.mp hy).2 h
  have hsub : s.image d ⊆ range N := by
    intro j hj
    obtain ⟨i, his, rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (mem_filter.mp his).2
  have hs : (∑ i, (N - d i)) ≤ ∑ j ∈ range N, (N - j) := by
    calc
      _ = ∑ i ∈ s, (N - d i) := (sum_subset (filter_subset _ _) (fun i _ hh ↦ by
        simp only [mem_filter, mem_univ, true_and, not_lt] at hh
        exact Nat.sub_eq_zero_of_le hh)).symm
      _ = ∑ j ∈ s.image d, (N - j) := (sum_image hinj).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ Nat.zero_le _)
  have h1 : (∑ i, (N - d i)) + ∑ i, d i = N * N := by
    rw [← sum_add_distrib]
    simp [Nat.sub_add_cancel (hdeg _), N]
  have h2 : (∑ j ∈ range N, (N - j)) + ∑ j ∈ range N, j = N * N := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _j ∈ range N, N := sum_congr rfl (fun j hj ↦ Nat.sub_add_cancel (mem_range.mp hj).le)
      _ = _ := by simp
  change (∑ j ∈ range N, j) ≤ ∑ i, d i
  omega

/-- **Taylor determinant bound with one remainder slot.** Let $N$ be the number of rows of $A$.
Write each row as a sum of $N+1$ vectors, indexed from zero. For each $m<N$, the $m$th vectors
in all rows are scalar multiples of a common vector; the last vectors are unrestricted. Suppose
each entry in slot $m$ of row $i$ has magnitude at most $C_i/\rho^m$, with $\rho\ge1$. Then
$|\det A|\rho^{N(N-1)/2}\le (N+1)^N N!\prod_i C_i$.

Source: [OpenMaths, *Two logarithms I: interpolation determinants*
(§8, (6.18)–(6.19))][openmaths2026twologsi]. Here the Taylor expansion is truncated at $N$. -/
public theorem taylor_slot_det_bound {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℝ)
    (P : I → Fin (Fintype.card I + 1) → I → ℝ) (C : I → ℝ) (ρ : ℝ) (hρ : 1 ≤ ρ)
    (hc : ∀ i, 0 ≤ C i) (hA : ∀ i j, A i j = ∑ m, P i m j)
    (hb : ∀ i m j, |P i m j| ≤ C i / ρ ^ m.val)
    (hr : ∀ m : Fin (Fintype.card I + 1), m.val < Fintype.card I →
      ∃ (c v : I → ℝ), ∀ i j, P i m j = c i * v j) :
    |A.det| * ρ ^ (∑ j ∈ range (Fintype.card I), j) ≤
      ((Fintype.card I : ℝ) + 1) ^ Fintype.card I * (Fintype.card I).factorial * ∏ i, C i := by
  classical
  let N := Fintype.card I
  let T := ∑ j ∈ range N, j
  let M := (N.factorial : ℝ) * ∏ i, C i
  have hp := zero_lt_one.trans_le hρ
  have hM : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun i _ ↦ hc i)
  let D (f : I → Fin (N+1)) := (Matrix.of fun i j ↦ P i (f i) j).det
  have hexp : A.det = ∑ f, D f := by
    have h := Matrix.detRowAlternating.toMultilinearMap.map_sum (fun i m ↦ P i m)
    change (Matrix.of (fun i ↦ ∑ m, P i m)).det = ∑ f, D f at h
    rw [← h]
    congr 1
    ext i j
    simpa only [Matrix.of_apply, Finset.sum_apply] using hA i j
  have hbound (f : I → Fin (N + 1)) : |D f| ≤ M / ρ ^ T := by
    by_cases hi : Set.InjOn (fun i ↦ (f i).val) {i | (f i).val < N}
    · have hs := det_abs_le_rows (Matrix.of fun i j ↦ P i (f i) j) (fun i ↦ C i / ρ ^ (f i).val)
        (fun i j ↦ hb i (f i) j)
      rw [prod_div_distrib, prod_pow_eq_pow_sum, ← mul_div_assoc] at hs
      exact hs.trans (div_le_div_of_nonneg_left hM (pow_pos hp _) (pow_le_pow_right₀ hρ
        (degree_sum f hi)))
    have hz : D f = 0 := by
      simp only [Set.InjOn, Set.mem_ofPred_eq] at hi
      push Not at hi
      obtain ⟨i, hi, j, hj, he, hne⟩ := hi
      have hef : f i = f j := Fin.ext he
      obtain ⟨c, v, hv⟩ := hr (f i) hi
      let B := Matrix.of fun t k ↦ if t = i ∨ t = j then v k else P t (f t) k
      have hB : B.det = 0 := det_zero_of_row_eq hne (by ext k; simp [B])
      let b (t : I) := if t = i ∨ t = j then c t else 1
      have hrow : (Matrix.of fun t k ↦ P t (f t) k) = Matrix.of (fun t k ↦ b t * B t k) := by
        ext t k
        by_cases h : t = i ∨ t = j
        · rcases h with rfl | rfl <;> simp [B, b, ← hef, hv]
        · simp [B, b, h]
      change (Matrix.of fun t k ↦ P t (f t) k).det = 0
      rw [hrow, det_mul_column, hB, mul_zero]
    rw [hz, abs_zero]
    exact div_nonneg hM (pow_nonneg hp.le _)
  change |A.det| * ρ ^ T ≤ _
  have hsum := (abs_sum_le_sum_abs D univ).trans (sum_le_sum fun f _ ↦ hbound f)
  rw [hexp]
  apply (le_div_iff₀ (pow_pos hp _)).mp
  convert hsum using 1
  simp [M, N, nsmul_eq_mul]
  ring

end MetaMathlibExt.StarkHeegner
