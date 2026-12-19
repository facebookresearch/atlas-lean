/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ShiftRegisterMixing
import Mathlib.Tactic

/-! # Eight binary registers: spread before singular contraction

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §4.1, Definition 4.7 and Lemma 4.8, pp. 85–86, concern support
and collision. These directed register examples and exact threshold values are computed here. -/

open Finset Matrix MathlibExt.Probability.ShiftRegister MathlibExt.Combinatorics.SpectralExpander

private abbrev zeroWord : Fin 3 → Bool := ![false, false, false]
private abbrev oneEnd : Fin 3 → Bool := ![false, false, true]
private noncomputable abbrev P := kernel Bool 3

example : P zeroWord oneEnd = 1 / 2 ∧ P oneEnd zeroWord = 0 := by
  have e := row_law Bool zeroWord oneEnd 1
  have h := row_law Bool oneEnd zeroWord 1
  have yes : oneEnd ∈ cylinder Bool zeroWord 1 := by decide +kernel
  have no : zeroWord ∉ cylinder Bool oneEnd 1 := by decide +kernel
  constructor <;> first | simpa [yes] using e | simpa [no] using h

example : (cylinder Bool zeroWord 2).card = 4 ∧
    (∑ y, ((P ^ 2) zeroWord y) ^ 2) = 1 / 4 ∧
      MathlibExt.Probability.MarkovMixing.tvDist ((P ^ 2) zeroWord) (fun _ ↦ 1 / 8) = 1 / 2 := by
  exact ⟨by decide +kernel, by convert profiles Bool zeroWord 2 using 1 <;> norm_num⟩

example : IsLeast {l : ℝ | 0 ≤ l ∧ IsSpectralBound (P ^ 2) l} 1 ∧
    IsLeast {l : ℝ | 0 ≤ l ∧ IsSpectralBound (P ^ 3) l} 0 := by
  exact ⟨by simpa using optimal Bool 3 2, by simpa using optimal Bool 3 3⟩

example (x y : Fin 3 → Bool) : (P ^ 5) x y = 1 / 8 := by
  have h : y ∈ cylinder Bool x 5 := (support Bool x y 5).1.mpr fun i hi ↦ by omega
  norm_num [row_law, h]

/-- At `t = 0` the row is the point mass at the start. -/
example : (P ^ 0) zeroWord zeroWord = 1 ∧ (P ^ 0) zeroWord oneEnd = 0 := by
  have yes : zeroWord ∈ cylinder Bool zeroWord 0 := by decide +kernel
  have no : oneEnd ∉ cylinder Bool zeroWord 0 := by decide +kernel
  exact ⟨by rw [row_law, ite_eq_left yes]; simp, by rw [row_law, ite_eq_right no]⟩

/-- A zero-length register over a nonempty alphabet: the empty word has mass one at every time. -/
example (x y : Fin 0 → Bool) (t : ℕ) : (kernel Bool 0 ^ t) x y = 1 := by
  have h : y ∈ cylinder Bool x t := (support Bool x y t).1.mpr fun i _ ↦ i.elim0
  simp [row_law, h]

/-- A singleton alphabet: every row is already uniform, at distance zero from uniform. -/
example (x : Fin 3 → Unit) (t : ℕ) :
    MathlibExt.Probability.MarkovMixing.tvDist ((kernel Unit 3 ^ t) x) (fun _ ↦ 1) = 0 := by
  simpa using (profiles Unit x t).2
