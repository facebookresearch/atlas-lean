/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.OfDigits

/-! # Cantor's decimal diagonal with a unique expansion -/

@[expose] public section

namespace DecimalDiagonal

open Real

/-- **Diagonal digits in the interior of the decimal alphabet.**
Given countably many infinite decimal rows, form a new row whose digit at position $i$ is five
when row $i$ has a four there, and four otherwise. Positions and rows are numbered from zero,
so position zero means tenths. The construction operates on digits, not on rounded reals.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, Theorem 5.2.4, p. 166, displayed digit choice in the proof. We shift the
indices by one and allow arbitrary supplied representations, including recurring nines. -/
def escapeDigits (rows : ℕ → ℕ → Fin 10) (i : ℕ) : Fin 10 :=
  if rows i i = 4 then 5 else 4

private theorem head_split (s : ℕ → Fin 10) :
    10 * ofDigits s = s 0 + ofDigits (fun i => s (i+1)) := by
  rw [ofDigits_eq_sum_add_ofDigits s 1]
  simp only [Finset.sum_range_one, ofDigitsTerm, zero_add, pow_one, Nat.cast_ofNat]
  ring

private theorem interior {s : ℕ → Fin 10} (hs : ∀ i, s i = 4 ∨ s i = 5) :
    0 < ofDigits s ∧ ofDigits s < 1 := by
  have hh := head_split s
  have hl := ofDigits_nonneg (fun i => s (i+1))
  have hu := ofDigits_le_one (fun i => s (i+1))
  rcases hs 0 with h | h <;> rw [h] at hh <;> norm_num at hh <;> constructor <;> linarith

private theorem agree_head {s d : ℕ → Fin 10} (hs : ∀ i, s i = 4 ∨ s i = 5)
    (h : ofDigits s = ofDigits d) : s 0 = d 0 ∧
      ofDigits (fun i => s (i+1)) = ofDigits (fun i => d (i+1)) := by
  have h₁ := head_split s
  have h₂ := head_split d
  rw [h] at h₁
  obtain ⟨hl, hu⟩ := interior (fun i => hs (i+1))
  have dl := ofDigits_nonneg (fun i => d (i+1))
  have du := ofDigits_le_one (fun i => d (i+1))
  have hsame : s 0 = d 0 := by
    apply Fin.ext
    by_contra hn
    rcases lt_or_gt_of_ne hn with hh | hh
    · have hgap : ((s 0).val : ℝ) + 1 ≤ (d 0).val := by exact_mod_cast hh
      linarith
    · have hgap : ((d 0).val : ℝ) + 1 ≤ (s 0).val := by exact_mod_cast hh
      linarith
  rw [hsame] at h₁
  exact ⟨hsame, by linarith⟩

/-- **A decimal made only of fours and fives has no second expansion.**
Let $s$ be an infinite decimal digit stream with every digit either four or five. For an arbitrary
decimal stream $d$, their real sums $\sum_{i\ge0}d_i/10^{i+1}$ (and likewise for $s$) agree if
and only if the streams agree at every position. No convention restricting $d$ to a canonical
expansion is needed: even eventual zeros or nines on that side are allowed.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, proof of Theorem 5.2.4, pp. 166–167, compares digits of the constructed real
with the corresponding listed real. Here we justify that comparison for the chosen digits,
without assuming uniqueness for decimal expansions in general. -/
theorem ofDigits_eq_iff {s d : ℕ → Fin 10} (hs : ∀ i, s i = 4 ∨ s i = 5) :
    ofDigits s = ofDigits d ↔ s = d := by
  refine ⟨fun h => funext fun k => ?_, congrArg ofDigits⟩
  induction k generalizing s d with
  | zero => exact (agree_head hs h).1
  | succ k ih => exact ih (fun i => hs (i+1)) (agree_head hs h).2

/-- **The displayed antidiagonal escapes the values, not just the spellings.**
For any sequence of decimal digit rows, the real represented by the four-or-five antidiagonal
lies strictly between zero and one and differs from the value of every row. Rows may repeat,
may represent one, and need not use the canonical representation of their real value.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, Theorem 5.2.4, pp. 166–167, constructs the antidiagonal for a putative listing
of the half-open unit interval. Here the same construction works on any array of decimal rows. -/
theorem escape_value (rows : ℕ → ℕ → Fin 10) :
    ofDigits (escapeDigits rows) ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ i, ofDigits (escapeDigits rows) ≠ ofDigits (rows i) := by
  have h (i) : escapeDigits rows i = 4 ∨ escapeDigits rows i = 5 := by
    unfold escapeDigits; split <;> simp
  refine ⟨interior h, fun i he => ?_⟩
  have hh := congrFun ((ofDigits_eq_iff h).mp he) i
  by_cases hx : rows i i = 4 <;> simp [escapeDigits, hx] at hh
  · exact hx hh.symm

/-- **Explicit omitted real for every list in the unit interval.**
For any sequence $f$ of reals in $[0,1)$, take the canonical decimal digits of each row and
apply the four-or-five diagonal rule. Its decimal sum belongs to $(0,1)$ but not to the range of
$f$. The formula needs no injectivity or surjectivity assumption on the proposed list.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, Theorem 5.2.4, pp. 166–167, displays this digit-by-digit construction to rule
out a bijection onto the half-open interval. We take canonical input digits for a real list. -/
theorem escape_real_list (f : ℕ → ℝ) (hf : ∀ i, f i ∈ Set.Ico (0 : ℝ) 1) :
    let x := ofDigits (escapeDigits fun i => digits (f i) 10)
    x ∈ Set.Ioo (0 : ℝ) 1 ∧ x ∉ Set.range f := by
  obtain ⟨hx, hrows⟩ := escape_value (fun i => digits (f i) 10)
  refine ⟨hx, ?_⟩
  rintro ⟨i, hi⟩
  exact hrows i ((Real.ofDigits_digits (b := 10) (by decide) (hf i)).trans hi).symm

end DecimalDiagonal
