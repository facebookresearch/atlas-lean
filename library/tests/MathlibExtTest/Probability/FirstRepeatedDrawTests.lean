/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FirstRepeatedDraw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tests for the first repeated draw

* One answer: it is kept, after two draws.
* Two answers with the probabilities $q$ and $1 - q$: the first is kept with probability
  $q^2(3 - 2q)$, that of a majority of three draws, after $2 + 2q(1 - q)$ draws on average.
* The law $(2/5, 3/10, 3/10)$: the most likely answer is kept with probability $274/625$, above
  $2/5$, after $719/250$ draws on average.
* The law $(1/2, 1/4, 1/4)$: the answers are kept with the probabilities $19/32$ and $13/64$, after
  $45/16$ draws on average.
* A law with a zero, $(1/2, 1/2, 0)$: the answer of probability $0$ is never kept, the two others
  are kept with probability $1/2$, after $5/2$ draws on average.
* Equal probabilities on $n \ge 1$ answers: each is kept with probability $1/n$.

Every hypothesis is proved.
-/

open MathlibExt.Probability.FirstRepeatedDraw Finset

namespace FirstRepeatedDrawTests

/-! ### One answer -/

-- With one answer it is kept, after two draws.
example : keptLaw (fun _ : Unit => (1 : ℝ)) () = 1 ∧ meanDraws (fun _ : Unit => (1 : ℝ)) = 2 := by
  have hp1 : ∑ _y : Unit, (1 : ℝ) = 1 := by simp
  refine ⟨?_, ?_⟩
  · rw [keptLaw_eq.2.1 hp1 (), show univ.erase () = ∅ by decide]
    simp only [Fintype.card_unit, sum_range_succ, sum_range_zero, Multiset.esymm_zero,
      Finset.empty_val, Multiset.map_zero, Multiset.esymm_of_card_lt (s := (0 : Multiset ℝ))
      (n := 1) (by simp)]
    norm_num
  · rw [meanDraws_eq.1 hp1]
    simp [sum_range_succ, Multiset.esymm, Multiset.powersetCard_one]
    norm_num

/-! ### Two answers -/

-- Two answers with the probabilities `q` and `1 - q`: the first is kept with probability
-- `q² (3 - 2q)`, that of a majority of three draws, after `2 + 2q(1 - q)` draws on average.
example (q : ℝ) : keptLaw ![q, 1 - q] 0 = q ^ 2 * (3 - 2 * q) ∧
    meanDraws ![q, 1 - q] = 2 + 2 * q * (1 - q) := by
  have hp1 : ∑ y, (![q, 1 - q] : Fin 2 → ℝ) y = 1 := by simp [Fin.sum_univ_two]
  refine ⟨?_, ?_⟩
  · rw [keptLaw_eq.2.1 hp1 0, show univ.erase (0 : Fin 2) = {1} by decide]
    simp only [Finset.esymm_map_val, Fintype.card_fin, sum_range_succ, sum_range_zero,
      powersetCard_one, powersetCard_zero, sum_singleton, sum_map, prod_empty,
      powersetCard_eq_empty.mpr (show ({1} : Finset (Fin 2)).card < 2 by decide), sum_empty]
    norm_num [Nat.factorial]
    left
    ring
  · rw [meanDraws_eq.1 hp1]
    simp only [Finset.esymm_map_val, Fintype.card_fin, sum_range_succ, sum_range_zero,
      powersetCard_one, powersetCard_zero, sum_singleton, sum_map, prod_empty,
      show powersetCard 2 (univ : Finset (Fin 2)) = {{0, 1}} by decide]
    norm_num [Nat.factorial, Fin.sum_univ_two, prod_pair]
    ring

/-! ### Three answers -/

-- The elementary symmetric sums of three weights.
private theorem esymm_univ_three (p : Fin 3 → ℝ) :
    ((univ : Finset (Fin 3)).val.map p).esymm 1 = p 0 + p 1 + p 2 ∧
    ((univ : Finset (Fin 3)).val.map p).esymm 2 = p 0 * p 1 + p 0 * p 2 + p 1 * p 2 ∧
    ((univ : Finset (Fin 3)).val.map p).esymm 3 = p 0 * p 1 * p 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.esymm_map_val, powersetCard_one]
    simp [Fin.sum_univ_three]
  · rw [Finset.esymm_map_val, show powersetCard 2 (univ : Finset (Fin 3)) =
      {{0, 1}, {0, 2}, {1, 2}} by decide, sum_insert (by decide), sum_insert (by decide),
      sum_singleton, prod_pair (by decide), prod_pair (by decide), prod_pair (by decide)]
    ring
  · rw [Finset.esymm_map_val, show powersetCard 3 (univ : Finset (Fin 3)) = {{0, 1, 2}} by decide,
      sum_singleton, prod_insert (by decide), prod_pair (by decide)]
    ring

-- The elementary symmetric sums of two of three weights.
private theorem esymm_pair_of_three (p : Fin 3 → ℝ) (i j k : Fin 3) (h : univ.erase i = {j, k})
    (hjk : j ≠ k) :
    ((univ.erase i).val.map p).esymm 1 = p j + p k ∧
    ((univ.erase i).val.map p).esymm 2 = p j * p k ∧
    ((univ.erase i).val.map p).esymm 3 = 0 := by
  rw [h]
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.esymm_map_val, powersetCard_one, sum_map]
    simp [sum_pair hjk]
  · rw [Finset.esymm_map_val, show (2 : ℕ) = ({j, k} : Finset (Fin 3)).card by
      rw [card_pair hjk], powersetCard_self, sum_singleton, prod_pair hjk]
  · rw [Finset.esymm_map_val, powersetCard_eq_empty.mpr (by rw [card_pair hjk]; norm_num),
      sum_empty]

-- The law and the mean number of draws for three answers.
private theorem three_answers {p : Fin 3 → ℝ} (hp1 : ∑ y, p y = 1) :
    keptLaw p 0 = p 0 ^ 2 * (1 + 2 * (p 1 + p 2) + 6 * (p 1 * p 2)) ∧
    keptLaw p 1 = p 1 ^ 2 * (1 + 2 * (p 0 + p 2) + 6 * (p 0 * p 2)) ∧
    meanDraws p = 2 + 2 * (p 0 * p 1 + p 0 * p 2 + p 1 * p 2) + 6 * (p 0 * p 1 * p 2) := by
  obtain ⟨e1, e2, e3⟩ := esymm_univ_three p
  obtain ⟨a1, a2, a3⟩ := esymm_pair_of_three p 0 1 2 (by decide) (by decide)
  obtain ⟨b1, b2, b3⟩ := esymm_pair_of_three p 1 0 2 (by decide) (by decide)
  have hs : p 0 + p 1 + p 2 = 1 := by simpa [Fin.sum_univ_three] using hp1
  refine ⟨?_, ?_, ?_⟩
  · rw [keptLaw_eq.2.1 hp1 0]
    simp only [Fintype.card_fin, sum_range_succ, sum_range_zero, Multiset.esymm_zero, a1, a2, a3]
    norm_num [Nat.factorial]
  · rw [keptLaw_eq.2.1 hp1 1]
    simp only [Fintype.card_fin, sum_range_succ, sum_range_zero, Multiset.esymm_zero, b1, b2, b3]
    norm_num [Nat.factorial]
  · rw [meanDraws_eq.1 hp1]
    simp only [Fintype.card_fin, sum_range_succ, sum_range_zero, Multiset.esymm_zero, e1, e2, e3]
    norm_num [Nat.factorial]
    rw [hs]
    ring

-- The law `(2/5, 3/10, 3/10)`: the most likely answer is kept with probability `274/625`, above
-- `2/5`, after `719/250` draws on average.
example : keptLaw ![2 / 5, 3 / 10, 3 / 10] 0 = 274 / 625 ∧
    meanDraws ![2 / 5, 3 / 10, 3 / 10] = 719 / 250 := by
  have hp1 : ∑ y, (![2 / 5, 3 / 10, 3 / 10] : Fin 3 → ℝ) y = 1 := by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    norm_num
  obtain ⟨h0, -, hN⟩ := three_answers hp1
  refine ⟨?_, ?_⟩
  · rw [h0]; norm_num
  · rw [hN]; norm_num

-- The law `(1/2, 1/4, 1/4)`: the answers are kept with probabilities `19/32` and `13/64`, after
-- `45/16` draws on average.
example : keptLaw ![1 / 2, 1 / 4, 1 / 4] 0 = 19 / 32 ∧ keptLaw ![1 / 2, 1 / 4, 1 / 4] 1 = 13 / 64 ∧
    meanDraws ![1 / 2, 1 / 4, 1 / 4] = 45 / 16 := by
  have hp1 : ∑ y, (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) y = 1 := by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    norm_num
  obtain ⟨h0, h1, hN⟩ := three_answers hp1
  refine ⟨?_, ?_, ?_⟩
  · rw [h0]; norm_num
  · rw [h1]; norm_num
  · rw [hN]; norm_num

-- A law with a zero, `(1/2, 1/2, 0)`: the answer of probability `0` is never kept, the two others
-- are kept with probability `1/2`, after `5/2` draws on average.
example : keptLaw ![1 / 2, 1 / 2, 0] 2 = 0 ∧ keptLaw ![1 / 2, 1 / 2, 0] 0 = 1 / 2 ∧
    meanDraws ![1 / 2, 1 / 2, 0] = 5 / 2 := by
  have hp1 : ∑ y, (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) y = 1 := by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    norm_num
  obtain ⟨h0, -, hN⟩ := three_answers hp1
  refine ⟨?_, ?_, ?_⟩
  · rw [keptLaw_eq.2.1 hp1 2]; simp
  · rw [h0]; norm_num
  · rw [hN]; norm_num

/-! ### Equal probabilities -/

-- With `n ≥ 1` equally likely answers, each is kept with probability `1/n`.
example {n : ℕ} (hn : 1 ≤ n) (i : Fin n) : keptLaw (fun _ : Fin n => (1 / n : ℝ)) i = 1 / n := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hp1 : ∑ _y : Fin n, (1 / n : ℝ) = 1 := by simp [hn0]
  obtain ⟨hcross, -, -⟩ := keptLaw_favours_likely hp1
  have heq : ∀ j, keptLaw (fun _ : Fin n => (1 / n : ℝ)) j =
      keptLaw (fun _ : Fin n => (1 / n : ℝ)) i := fun j => by
    rcases eq_or_ne j i with rfl | hji
    · rfl
    have := hcross j i hji
    simp only [sub_self, mul_zero, zero_mul] at this
    have h1n : (1 / n : ℝ) ≠ 0 := by positivity
    exact mul_right_cancel₀ h1n (sub_eq_zero.mp this)
  have hsum := (keptLaw_eq (p := fun _ : Fin n => (1 / n : ℝ))).2.2.1 hp1
  rw [sum_congr rfl fun j _ => heq j, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  field_simp
  linarith

end FirstRepeatedDrawTests
