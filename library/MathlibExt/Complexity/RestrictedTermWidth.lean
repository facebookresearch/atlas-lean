/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

@[expose] public section

namespace MathlibExt.Complexity.RandomRestriction

open Finset
open scoped BigOperators

open scoped Classical in
/-- **Width of one DNF term after a random restriction.** In a conjunction of $t$ distinct
literals, independently leave each literal unset with probability $1/2$, satisfy it with
probability $1/4$, or falsify it with probability $1/4$. The width is zero if any literal is
falsified and otherwise is the number left unset. For positive $w$ the probability of width at
least $w$ is at most $(3/4)^w$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §4.3, Definition 4.15, p. 98, and Lemma 4.19, p. 99. -/
theorem restricted_term_width_tail (t w : ℕ) (hw : 0 < w) :
    let width := fun r : Fin t → Bool × Bool =>
      if ∃ i, r i = (false, false) then 0 else (univ.filter fun i => (r i).1).card
    (((univ.filter fun r => w ≤ width r).card : ℝ) / 4 ^ t) ≤ (3 / 4 : ℝ) ^ w := by
  classical
  intro width
  by_cases ht : w ≤ t
  · let keep := (univ : Finset (Bool × Bool)).erase (false, false)
    have size : keep.card = 3 := by decide
    have sub : (univ.filter fun r => w ≤ width r) ⊆ Fintype.piFinset (fun _ : Fin t => keep) := by
      intro r hr
      apply Fintype.mem_piFinset.mpr
      intro i
      apply mem_erase.mpr
      refine ⟨?_, mem_univ _⟩
      intro hi
      have := (mem_filter.mp hr).2
      simp [width, show ∃ j, r j = (false, false) from ⟨i, hi⟩] at this
      omega
    have count := card_le_card sub
    rw [Fintype.card_piFinset, size] at count
    simp only [prod_const, card_univ, Fintype.card_fin] at count
    calc
      _ ≤ (3 : ℝ)^t / 4^t := by gcongr; exact_mod_cast count
      _ = (3/4 : ℝ)^t := (div_pow ..).symm
      _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) ht
  · have none : (univ.filter fun r => w ≤ width r) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro r hr
      have h := (mem_filter.mp hr).2
      have hcard := card_le_univ (univ.filter fun i : Fin t => (r i).1)
      simp only [Fintype.card_fin] at hcard
      dsimp [width] at h; split at h <;> omega
    rw [none]; simp only [card_empty, Nat.cast_zero, zero_div]; exact pow_nonneg (by norm_num) _

end MathlibExt.Complexity.RandomRestriction
