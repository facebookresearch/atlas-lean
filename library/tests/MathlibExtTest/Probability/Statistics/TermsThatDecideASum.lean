/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.TermsThatDecideASum
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Tests for terms that decide a sum

* Margins $(1, 1, -1)$: two wins and one loss; one question must be left out and one margin
  reversed.
* Margins $(5, -1, -1)$: one question decides the sum, and reversing the margin $5$ suffices.
* Margins $(1, 1, 1)$: all three questions must be left out, and no set of left-out questions makes
  the sum negative.
* Equal positive margins: every question must be left out.
* A sum at most $0$: no question needs to be left out.
* Margins $1$ on $5100$ questions and $-1$ on $4900$: $200$ questions must be left out, $100$
  margins reversed, the sign statistic is $2$ and the ratio $(W - L)/(W + L)$ is $1/50$.
-/

open Finset
open MathlibExt.Probability.Statistics.TermsThatDecideASum

namespace MathlibExtTest.Probability.Statistics.TermsThatDecideASum

/-- Margins $(1, 1, -1)$: two wins and one loss. -/
example : wins (![1, 1, -1] : Fin 3 → ℝ) = 2 ∧ losses (![1, 1, -1] : Fin 3 → ℝ) = 1 := by
  constructor
  · have e : (univ.filter fun i : Fin 3 => (![1, 1, -1] : Fin 3 → ℝ) i = 1) = {0, 1} := by
      ext i
      fin_cases i <;> norm_num
    rw [wins, e]
    rfl
  · have e : (univ.filter fun i : Fin 3 => (![1, 1, -1] : Fin 3 → ℝ) i = -1) = {2} := by
      ext i
      fin_cases i <;> norm_num
    rw [losses, e]
    rfl

/-- With margins $(1, 1, -1)$ one question must be left out, and one margin must be reversed. -/
example :
    IsLeast {k | ∃ T : Finset (Fin 3), T.card = k ∧ ∑ i ∈ Tᶜ, (![1, 1, -1] : Fin 3 → ℝ) i ≤ 0} 1 ∧
    IsLeast {k | ∃ T : Finset (Fin 3), T.card = k ∧
      ∑ i ∈ Tᶜ, (![1, 1, -1] : Fin 3 → ℝ) i - ∑ i ∈ T, (![1, 1, -1] : Fin 3 → ℝ) i ≤ 0} 1 := by
  have hd : ∀ i, (![1, 1, -1] : Fin 3 → ℝ) i = -1 ∨ (![1, 1, -1] : Fin 3 → ℝ) i = 0 ∨
      (![1, 1, -1] : Fin 3 → ℝ) i = 1 := fun i => by fin_cases i <;> norm_num
  have hW : wins (![1, 1, -1] : Fin 3 → ℝ) = 2 := by
    have e : (univ.filter fun i : Fin 3 => (![1, 1, -1] : Fin 3 → ℝ) i = 1) = {0, 1} := by
      ext i
      fin_cases i <;> norm_num
    rw [wins, e]
    rfl
  have hL : losses (![1, 1, -1] : Fin 3 → ℝ) = 1 := by
    have e : (univ.filter fun i : Fin 3 => (![1, 1, -1] : Fin 3 → ℝ) i = -1) = {2} := by
      ext i
      fin_cases i <;> norm_num
    rw [losses, e]
    rfl
  have h1 := ((leave_out_unit_margins _).2 hd).1
  have h2 := (reverse_margins _).2.2 hd
  rw [hW, hL] at h1 h2
  exact ⟨h1, h2⟩

/-- With margins $(5, -1, -1)$ one question decides the sum, although the other two questions go
the other way, and reversing the margin $5$ also suffices. -/
example :
    IsLeast {k | ∃ T : Finset (Fin 3), T.card = k ∧ ∑ i ∈ Tᶜ, (![5, -1, -1] : Fin 3 → ℝ) i ≤ 0} 1 ∧
    ∃ T : Finset (Fin 3), T.card = 1 ∧
      ∑ i ∈ Tᶜ, (![5, -1, -1] : Fin 3 → ℝ) i - ∑ i ∈ T, (![5, -1, -1] : Fin 3 → ℝ) i ≤ 0 := by
  have hS : ∀ i ∈ ({0} : Finset (Fin 3)), ∀ j ∉ ({0} : Finset (Fin 3)),
      (![5, -1, -1] : Fin 3 → ℝ) j ≤ (![5, -1, -1] : Fin 3 → ℝ) i := by
    intro i hi j hj
    simp only [mem_singleton] at hi hj
    subst hi
    fin_cases j <;> simp_all <;> norm_num
  have hsum : ∑ i, (![5, -1, -1] : Fin 3 → ℝ) i = 3 := by
    rw [Fin.sum_univ_three]
    norm_num
  have hS0 : ∑ i ∈ ({0} : Finset (Fin 3)), (![5, -1, -1] : Fin 3 → ℝ) i = 5 := by simp
  obtain ⟨-, h1⟩ := leave_out_iff_largest_sum (![5, -1, -1] : Fin 3 → ℝ)
  refine ⟨⟨(h1 {0} hS).2 (by rw [hsum, hS0]; norm_num), ?_⟩,
    ((reverse_margins _).1 {0} hS).2 (by rw [hsum, hS0]; norm_num)⟩
  rintro k ⟨T, rfl, hT⟩
  by_contra hk
  have hT0 : T = ∅ := card_eq_zero.1 (by omega)
  subst hT0
  simp only [compl_empty, hsum] at hT
  norm_num at hT

/-- When every margin is $1$, all three questions must be left out, and no set of left-out
questions makes the sum negative. -/
example :
    IsLeast {k | ∃ T : Finset (Fin 3), T.card = k ∧ ∑ i ∈ Tᶜ, (fun _ => (1 : ℝ)) i ≤ 0} 3 ∧
    ∀ T : Finset (Fin 3), 0 ≤ ∑ i ∈ Tᶜ, (fun _ => (1 : ℝ)) i := by
  have hd : ∀ i : Fin 3, (fun _ => (1 : ℝ)) i = -1 ∨ (fun _ => (1 : ℝ)) i = 0 ∨
      (fun _ => (1 : ℝ)) i = 1 := fun _ => Or.inr (Or.inr rfl)
  have hW : wins (fun _ : Fin 3 => (1 : ℝ)) = 3 := by simp [wins]
  have hL : losses (fun _ : Fin 3 => (1 : ℝ)) = 0 := by
    simp only [losses]
    norm_num
  have h1 := ((leave_out_unit_margins _).2 hd).1
  rw [hW, hL] at h1
  exact ⟨h1, fun T => sum_nonneg fun _ _ => zero_le_one⟩

/-- With equal positive margins, every question must be left out. -/
example (c : ℝ) (hc : 0 < c) :
    IsLeast {k | ∃ T : Finset (Fin 3), T.card = k ∧ ∑ i ∈ Tᶜ, (fun _ => c) i ≤ 0} 3 := by
  obtain ⟨⟨T₀, hT₀, hs₀⟩, h⟩ := leave_out_iff_largest_sum (fun _ : Fin 3 => c)
  refine ⟨⟨T₀, by simpa using hT₀, hs₀⟩, ?_⟩
  rintro k ⟨T, rfl, hT⟩
  have := (h T (fun _ _ _ _ => le_rfl)).1 ⟨T, rfl, hT⟩
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at this
  have hk : (3 : ℝ) ≤ T.card := le_of_mul_le_mul_right this hc
  exact_mod_cast hk

/-- When the sum is not positive, no question needs to be left out. -/
example (d : Fin 4 → ℝ) (hd : ∑ i, d i ≤ 0) :
    IsLeast {k | ∃ T : Finset (Fin 4), T.card = k ∧ ∑ i ∈ Tᶜ, d i ≤ 0} 0 :=
  ⟨⟨∅, card_empty, by simpa using hd⟩, fun _ _ => Nat.zero_le _⟩

/-- Margins $1$ on $5100$ questions and $-1$ on $4900$: $200$ questions must be left out, and
$100$ margins must be reversed; the sign statistic is $2$ and the ratio $(W - L)/(W + L)$ is
$1/50$. -/
example :
    IsLeast {k | ∃ T : Finset (Fin 10000), T.card = k ∧
      ∑ i ∈ Tᶜ, (fun i : Fin 10000 => if (i : ℕ) < 5100 then (1 : ℝ) else -1) i ≤ 0} 200 ∧
    IsLeast {k | ∃ T : Finset (Fin 10000), T.card = k ∧
      ∑ i ∈ Tᶜ, (fun i : Fin 10000 => if (i : ℕ) < 5100 then (1 : ℝ) else -1) i -
        ∑ i ∈ T, (fun i : Fin 10000 => if (i : ℕ) < 5100 then (1 : ℝ) else -1) i ≤ 0} 100 ∧
    ((5100 : ℝ) - 4900) / √((5100 : ℝ) + 4900) = 2 ∧
    ((5100 : ℝ) - 4900) / (5100 + 4900) = 1 / 50 := by
  set d : Fin 10000 → ℝ := fun i => if (i : ℕ) < 5100 then 1 else -1 with hdef
  have hd : ∀ i, d i = -1 ∨ d i = 0 ∨ d i = 1 := fun i => by
    by_cases h : (i : ℕ) < 5100 <;> simp [hdef, h]
  have e1 : (univ.filter fun i => d i = 1) = univ.filter fun i : Fin 10000 => (i : ℕ) < 5100 := by
    ext i
    by_cases h : (i : ℕ) < 5100
    · simp [hdef, h]
    · simp only [hdef, h, ↓reduceIte, mem_filter, mem_univ, true_and]
      norm_num
  have e2 : (univ.filter fun i => d i = -1) =
      univ.filter fun i : Fin 10000 => ¬ (i : ℕ) < 5100 := by
    ext i
    by_cases h : (i : ℕ) < 5100
    · simp only [hdef, h, ↓reduceIte, mem_filter, mem_univ, true_and, not_true_eq_false,
        iff_false]
      norm_num
    · simp only [hdef, h, ↓reduceIte, mem_filter, mem_univ, true_and, not_false_eq_true]
  have hW : wins d = 5100 := by
    rw [wins, e1, Fin.card_filter_val_lt]
    rfl
  have hL : losses d = 4900 := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin 10000)))
      (fun i : Fin 10000 => (i : ℕ) < 5100)
    rw [card_univ, Fintype.card_fin, Fin.card_filter_val_lt] at h
    rw [losses, e2]
    omega
  have h1 := ((leave_out_unit_margins d).2 hd).1
  have h2 := (reverse_margins d).2.2 hd
  rw [hW, hL] at h1 h2
  refine ⟨h1, h2, ?_, by norm_num⟩
  rw [show (5100 : ℝ) + 4900 = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

end MathlibExtTest.Probability.Statistics.TermsThatDecideASum
