/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-!
# Terminal domino placements on a finite strip

## References

* [A. R. Karlin and Y. Peres, *Game Theory, Alive* (Exercise 1.8, p. 33)][karlin2016alive]
-/

@[expose] public section
namespace MathlibExt.GameTheory.TerminalDominoCensus

open Finset

/-- **Gap encoding of a completed strip.** A strip of $n$ cells with $k$ nonoverlapping
dominoes has $k+1$ gaps of uncovered cells, counted before, between, and after the ordered
dominoes. A nonnegative integer gap vector determines the board by interleaving its gaps
and the $k$ dominoes. It fills exactly $n$ cells when $2k+\sum_i g_i=n$. It is terminal
when no gap fits another domino ($g_i \le 1$ for all $i$). Placements are counted with the
strip oriented, not up to reflection.

Exercise 1.8 describes the strip game; the terminal gap representation is defined here.

Source: [A. R. Karlin and Y. Peres, *Game Theory, Alive* (Exercise 1.8, p. 33)][karlin2016alive]. -/
def Terminal (n k : ℕ) (g : Fin (k + 1) → ℕ) := 2 * k + (∑ i, g i) = n ∧ ∀ i, g i ≤ 1

/-- **Existence of terminal gap vectors.** A terminal gap vector of $k+1$ gaps on an
$n$-cell strip (satisfying $2k+\sum_i g_i=n$ and $g_i \le 1$ for every $i$) exists if and
only if $2k \le n \le 3k+1$.

Exercise 1.8 asks about winning play on a strip; the existence condition for terminal gap
vectors is proved here.

Source: [A. R. Karlin and Y. Peres, *Game Theory, Alive* (Exercise 1.8, p. 33)][karlin2016alive]. -/
theorem census (n k : ℕ) :
    (∃ g, Terminal n k g) ↔ 2 * k ≤ n ∧ n ≤ 3 * k + 1 := by
  classical
  constructor
  · rintro ⟨g, fill, cap⟩; have h := sum_le_sum (s := univ) fun i _ => cap i
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h; omega
  · rintro ⟨lo, hi⟩; let G := (univ : Finset (Fin (k + 1))).filter fun i => i.val < n - 2 * k
    have card : G.card = n - 2 * k := by
      dsimp [G]; rw [Fin.card_filter_val_lt, min_eq_right (by omega)]
    refine ⟨fun i => if i ∈ G then 1 else 0, ?_, ?_⟩
    · rw [← card_filter]; simp [card, show 2 * k + (n - 2 * k) = n by omega]
    · intro i; dsimp only; split_ifs <;> omega

/-- **Exact terminal-gap-vector enumeration.** There is a finite set of all terminal gap
vectors for an $n$-cell strip with $k$ dominoes. For $2k \le n$ it has
$\binom{k+1}{n-2k}$ members and otherwise it is empty. In the binomial's natural-number
form the gap count is $\max(0, n - 2k)$; the separate length guard excludes overfull
strips.

Exercise 1.8 specifies legal placements; the enumeration is proved here.

Source: [A. R. Karlin and Y. Peres, *Game Theory, Alive* (Exercise 1.8, p. 33)][karlin2016alive]. -/
theorem boards (n k : ℕ) :
    ∃ T : Finset (Fin (k + 1) → ℕ), (∀ g, g ∈ T ↔ Terminal n k g) ∧
      T.card = (if 2 * k ≤ n then (k + 1).choose (n - 2 * k) else 0) := by
  classical
  let mark (S : Finset (Fin (k + 1))) i : ℕ := if i ∈ S then 1 else 0
  have inj : Function.Injective mark := by
    intro S Q eq; ext i; have h := congrFun eq i; dsimp [mark] at h; split_ifs at h <;> simp_all
  by_cases fit : 2 * k ≤ n
  · let sets := (univ : Finset (Fin (k + 1))).powersetCard (n - 2 * k)
    refine ⟨sets.image mark, ?_, ?_⟩
    · intro g; constructor
      · intro h; obtain ⟨S, hS, rfl⟩ := mem_image.mp h; have sg := (mem_powersetCard.mp hS).2
        refine ⟨?_, ?_⟩
        · dsimp [mark]; rw [← card_filter]; simp [sg, show 2 * k + (n - 2 * k) = n by omega]
        · intro i; dsimp [mark]; split_ifs <;> omega
      · rintro ⟨fill, cap⟩; let S := univ.filter fun i => g i = 1
        have eq : mark S = g := by
          funext i; dsimp [mark, S]; simp only [mem_filter, mem_univ, true_and]
          split_ifs <;> have h := cap i <;> omega
        refine mem_image.mpr ⟨S, mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, eq⟩
        have h : (∑ i, g i) = S.card := by rw [← eq]; dsimp [mark]; rw [← card_filter]; simp
        omega
    · rw [card_image_of_injective _ inj, card_powersetCard, card_univ, Fintype.card_fin,
        ite_eq_left fit]
  · refine ⟨∅, ?_, by simp [fit]⟩; intro g; simp only [notMem_empty, false_iff]
    rintro ⟨fill, _⟩; omega

end MathlibExt.GameTheory.TerminalDominoCensus
