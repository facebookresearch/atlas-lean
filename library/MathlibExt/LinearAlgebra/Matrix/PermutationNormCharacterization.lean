/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# An analytic characterization of permutation matrices

A real `n × n` matrix is a permutation matrix if and only if it is doubly stochastic (nonnegative
with all row and column sums `1`) and every row and column has `ℓ¹` norm equal to its `ℓ²` norm.
For a nonnegative vector with entries summing to `1`, `‖·‖₂ ≤ ‖·‖₁ = 1` with equality exactly when
one entry is `1` and the others vanish.
-/

@[expose] public section

open Finset

namespace Matrix

section

private lemma sq_le_self_of_nonneg_of_le_one (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ^ 2 ≤ x := by
  nlinarith [sq_nonneg (1 - x)]

private lemma sum_sq_le_one {n : ℕ} (f : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hsum : ∑ i, f i = 1) :
    ∑ i, (f i) ^ 2 ≤ 1 := by
  have hle : ∀ i, f i ≤ 1 := fun i => by
    have := single_le_sum (f := f) (fun j _ => hf j) (mem_univ i)
    linarith
  calc ∑ i, (f i) ^ 2 ≤ ∑ i, f i :=
    sum_le_sum (fun i _ => sq_le_self_of_nonneg_of_le_one (f i) (hf i) (hle i))
  _ = 1 := hsum

private lemma zero_or_one_of_nonneg_sum_one_sum_sq_one {n : ℕ} (f : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hsum : ∑ i, f i = 1) (hsq : ∑ i, (f i) ^ 2 = 1) :
    ∀ i, f i = 0 ∨ f i = 1 := by
  have key : ∑ i, (f i - (f i) ^ 2) = 0 := by
    have h1 : ∑ i, (f i - (f i) ^ 2) = (∑ i, f i) - (∑ i, (f i) ^ 2) := by
      rw [Finset.sum_sub_distrib]
    rw [h1, hsum, hsq, sub_self]
  have hterms : ∀ i ∈ univ, 0 ≤ f i - (f i) ^ 2 := by
    intro i _
    have hle : f i ≤ 1 := by
      have := single_le_sum (f := f) (fun j _ => hf j) (mem_univ i)
      linarith
    have h1 : (0 : ℝ) ≤ f i := hf i
    have h2 : (0 : ℝ) ≤ 1 - f i := by linarith
    nlinarith [mul_nonneg h1 h2]
  intro i
  have hi := (sum_eq_zero_iff_of_nonneg hterms).mp key i (mem_univ i)
  have : f i * (1 - f i) = 0 := by nlinarith
  rcases mul_eq_zero.mp this with h | h
  · left; exact h
  · right; linarith

private lemma exists_unique_one {n : ℕ} (f : Fin n → ℝ)
    (hsum : ∑ i, f i = 1) (h01 : ∀ i, f i = 0 ∨ f i = 1) :
    ∃! i, f i = 1 := by
  have key : (univ.filter (fun i => f i = 1)).sum (fun _ => (1 : ℝ)) = 1 := by
    have hsplit : ∑ i : Fin n, f i =
        (univ.filter (fun i => f i = 1)).sum f +
        (univ.filter (fun i => ¬(f i = 1))).sum f := by
      rw [← sum_filter_add_sum_filter_not univ (fun i => f i = 1)]
    have h0 : (univ.filter (fun i => ¬(f i = 1))).sum f = 0 :=
      sum_eq_zero (fun i hi => ((h01 i).resolve_right (mem_filter.mp hi).2))
    have h1eq : (univ.filter (fun i => f i = 1)).sum f =
        (univ.filter (fun i => f i = 1)).sum (fun _ => (1 : ℝ)) :=
      sum_congr rfl (fun i hi => (mem_filter.mp hi).2)
    linarith
  have hcard : (univ.filter (fun i => f i = 1)).card = 1 := by
    have hc : ((univ.filter (fun i => f i = 1)).card : ℝ) = 1 := by
      rwa [sum_const, nsmul_eq_mul, mul_one] at key
    exact_mod_cast hc
  rw [card_eq_one] at hcard
  obtain ⟨a, ha⟩ := hcard
  refine ⟨a, ?_, ?_⟩
  · have : a ∈ univ.filter (fun i => f i = 1) := ha ▸ mem_singleton_self a
    exact (mem_filter.mp this).2
  · intro b hb
    have : b ∈ univ.filter (fun i => f i = 1) := mem_filter.mpr ⟨mem_univ b, hb⟩
    rw [ha] at this
    exact mem_singleton.mp this

private lemma perm_sum_row {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ∑ j : Fin n, (if σ i = j then (1 : ℝ) else 0) = 1 := by
  simp [sum_ite_eq]

private lemma perm_sum_col {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    ∑ i : Fin n, (if σ i = j then (1 : ℝ) else 0) = 1 := by
  have h : ∀ i, (if σ i = j then (1 : ℝ) else 0) = (if i = σ.symm j then 1 else 0) := by
    intro i
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; exact h2 (σ.injective (by rw [h1, Equiv.apply_symm_apply]))
    · exfalso; exact h1 (by rw [h2, Equiv.apply_symm_apply])
    · rfl
  simp_rw [h]; simp [sum_ite_eq']

private lemma perm_sum_sq_row {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ∑ j : Fin n, (if σ i = j then (1 : ℝ) else 0) ^ 2 = 1 := by
  have : ∀ j, (if σ i = j then (1 : ℝ) else 0) ^ 2 = (if σ i = j then (1 : ℝ) else 0) := by
    intro j; split_ifs <;> simp
  simp_rw [this]; exact perm_sum_row σ i

private lemma perm_sum_sq_col {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    ∑ i : Fin n, (if σ i = j then (1 : ℝ) else 0) ^ 2 = 1 := by
  have : ∀ i, (if σ i = j then (1 : ℝ) else 0) ^ 2 = (if σ i = j then (1 : ℝ) else 0) := by
    intro i; split_ifs <;> simp
  simp_rw [this]; exact perm_sum_col σ j

end

/-- A real square matrix is a permutation matrix if and only if it is doubly stochastic and the
`ℓ¹` and `ℓ²` norms of every row and every column agree. -/
theorem exists_perm_eq_ite_iff_sum_abs_sub_sqrt_eq_zero (n : ℕ)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    (∃ σ : Equiv.Perm (Fin n), ∀ i j, M i j = if σ i = j then (1 : ℝ) else 0) ↔
      ((((∑ i : Fin n, ((∑ j : Fin n, |M i j|) -
            Real.sqrt (∑ j : Fin n, (M i j) ^ 2))) +
          (∑ j : Fin n, ((∑ i : Fin n, |M i j|) -
            Real.sqrt (∑ i : Fin n, (M i j) ^ 2)))) = 0) ∧
        (∀ i j, 0 ≤ M i j) ∧
        (∀ j, ∑ i : Fin n, M i j = 1) ∧
        (∀ i, ∑ j : Fin n, M i j = 1)) := by
  constructor
  · rintro ⟨σ, hσ⟩
    have hnn : ∀ i j, 0 ≤ M i j := by
      intro i j; rw [hσ i j]; split_ifs <;> linarith
    have hrowsum : ∀ i, ∑ j : Fin n, M i j = 1 := by
      intro i
      have : ∑ j, M i j = ∑ j, (if σ i = j then (1 : ℝ) else 0) :=
        sum_congr rfl (fun j _ => hσ i j)
      rw [this]; exact perm_sum_row σ i
    have hcolsum : ∀ j, ∑ i : Fin n, M i j = 1 := by
      intro j
      have : ∑ i, M i j = ∑ i, (if σ i = j then (1 : ℝ) else 0) :=
        sum_congr rfl (fun i _ => hσ i j)
      rw [this]; exact perm_sum_col σ j
    refine ⟨?_, hnn, hcolsum, hrowsum⟩
    have hrowp : ∀ i, (∑ j : Fin n, |M i j|) - Real.sqrt (∑ j : Fin n, (M i j) ^ 2) = 0 := by
      intro i
      have h1 : ∑ j : Fin n, |M i j| = 1 := by
        rw [show ∑ j, |M i j| = ∑ j, M i j from
          sum_congr rfl (fun j _ => abs_of_nonneg (hnn i j))]
        exact hrowsum i
      have h2 : ∑ j : Fin n, (M i j) ^ 2 = 1 := by
        rw [show ∑ j, (M i j) ^ 2 = ∑ j, (if σ i = j then (1 : ℝ) else 0) ^ 2 from
          sum_congr rfl (fun j _ => by rw [hσ i j])]
        exact perm_sum_sq_row σ i
      rw [h1, h2, Real.sqrt_one, sub_self]
    have hcolp : ∀ j, (∑ i : Fin n, |M i j|) - Real.sqrt (∑ i : Fin n, (M i j) ^ 2) = 0 := by
      intro j
      have h1 : ∑ i : Fin n, |M i j| = 1 := by
        rw [show ∑ i, |M i j| = ∑ i, M i j from
          sum_congr rfl (fun i _ => abs_of_nonneg (hnn i j))]
        exact hcolsum j
      have h2 : ∑ i : Fin n, (M i j) ^ 2 = 1 := by
        rw [show ∑ i, (M i j) ^ 2 = ∑ i, (if σ i = j then (1 : ℝ) else 0) ^ 2 from
          sum_congr rfl (fun i _ => by rw [hσ i j])]
        exact perm_sum_sq_col σ j
      rw [h1, h2, Real.sqrt_one, sub_self]
    simp [hrowp, hcolp]
  · rintro ⟨hpen, hnn, hcolsum, hrowsum⟩
    have hrowabs : ∀ i, ∑ j : Fin n, |M i j| = 1 := by
      intro i
      rw [show ∑ j, |M i j| = ∑ j, M i j from
        sum_congr rfl (fun j _ => abs_of_nonneg (hnn i j))]
      exact hrowsum i
    have hrow_nonneg_term : ∀ i, 0 ≤ (∑ j : Fin n, |M i j|) -
        Real.sqrt (∑ j : Fin n, (M i j) ^ 2) := by
      intro i
      rw [hrowabs i]
      have hle : ∑ j, (M i j) ^ 2 ≤ 1 := sum_sq_le_one (fun j => M i j) (hnn i) (hrowsum i)
      have h0 : (0 : ℝ) ≤ ∑ j, (M i j) ^ 2 := sum_nonneg (fun j _ => sq_nonneg (M i j))
      linarith [Real.sqrt_le_one.mpr hle]
    have hcol_nonneg_term : ∀ j, 0 ≤ (∑ i : Fin n, |M i j|) -
        Real.sqrt (∑ i : Fin n, (M i j) ^ 2) := by
      intro j
      have hcolabs : ∑ i : Fin n, |M i j| = 1 := by
        rw [show ∑ i, |M i j| = ∑ i, M i j from
          sum_congr rfl (fun i _ => abs_of_nonneg (hnn i j))]
        exact hcolsum j
      rw [hcolabs]
      have hle : ∑ i, (M i j) ^ 2 ≤ 1 :=
        sum_sq_le_one (fun i => M i j) (fun i => hnn i j) (hcolsum j)
      linarith [Real.sqrt_le_one.mpr hle]
    have hrow_zero : ∀ i, (∑ j : Fin n, |M i j|) -
        Real.sqrt (∑ j : Fin n, (M i j) ^ 2) = 0 := by
      have hall : ∀ i ∈ univ, 0 ≤ (∑ j : Fin n, |M i j|) -
          Real.sqrt (∑ j : Fin n, (M i j) ^ 2) := fun i _ => hrow_nonneg_term i
      have hall2 : ∀ j ∈ univ, 0 ≤ (∑ i : Fin n, |M i j|) -
          Real.sqrt (∑ i : Fin n, (M i j) ^ 2) := fun j _ => hcol_nonneg_term j
      have hfirst : ∑ i : Fin n, ((∑ j : Fin n, |M i j|) -
            Real.sqrt (∑ j : Fin n, (M i j) ^ 2)) = 0 := by
        linarith [sum_nonneg hall, sum_nonneg hall2]
      intro i
      exact (sum_eq_zero_iff_of_nonneg hall).mp hfirst i (mem_univ i)
    have hrow_sq : ∀ i, ∑ j : Fin n, (M i j) ^ 2 = 1 := by
      intro i
      have h := hrow_zero i
      rw [hrowabs i] at h
      have hsq_le : ∑ j, (M i j) ^ 2 ≤ 1 := sum_sq_le_one (fun j => M i j) (hnn i) (hrowsum i)
      have hsq_nn : (0 : ℝ) ≤ ∑ j, (M i j) ^ 2 := sum_nonneg (fun j _ => sq_nonneg (M i j))
      nlinarith [Real.sq_sqrt hsq_nn, Real.sqrt_nonneg (∑ j, (M i j) ^ 2)]
    have h01 : ∀ i j, M i j = 0 ∨ M i j = 1 := by
      intro i
      exact zero_or_one_of_nonneg_sum_one_sum_sq_one (fun j => M i j) (hnn i) (hrowsum i)
        (hrow_sq i)
    have hexuniq : ∀ i, ∃! j, M i j = 1 := by
      intro i
      exact exists_unique_one (fun j => M i j) (hrowsum i) (h01 i)
    have hfex : ∀ i, ∃ j, M i j = 1 := fun i => (hexuniq i).exists
    choose f hf_val using hfex
    have hf_uniq : ∀ i j, M i j = 1 → j = f i := by
      intro i j hj
      exact (hexuniq i).unique hj (hf_val i)
    have hf_eq : ∀ i j, M i j = if f i = j then (1 : ℝ) else 0 := by
      intro i j
      by_cases h : f i = j
      · subst h; simp [hf_val i]
      · simp only [h, ↓reduceIte]
        exact (h01 i j).resolve_right (fun heq => h (hf_uniq i j heq).symm)
    have hf_inj : Function.Injective f := by
      intro a b hab
      by_contra hne
      have hMa : M a (f a) = 1 := hf_val a
      have hMb : M b (f a) = 1 := hab ▸ hf_val b
      have hsub : ({a, b} : Finset (Fin n)) ⊆ univ := subset_univ _
      have hpair : ({a, b} : Finset (Fin n)).card = 2 := card_pair hne
      have : ∑ i : Fin n, M i (f a) ≥ 2 := by
        calc ∑ i, M i (f a)
            ≥ ∑ i ∈ ({a, b} : Finset (Fin n)), M i (f a) :=
              sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hnn i (f a))
          _ = M a (f a) + M b (f a) := sum_pair hne
          _ = 2 := by linarith
      linarith [hcolsum (f a)]
    have hf_surj : Function.Surjective f := Finite.surjective_of_injective hf_inj
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
    exact ⟨σ, fun i j => by rw [hf_eq]; rfl⟩

end Matrix
