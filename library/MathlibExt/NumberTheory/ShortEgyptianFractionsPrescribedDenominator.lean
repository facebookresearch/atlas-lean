/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The statement is adapted from OpenAI's `openai/math` repository, revision
`3344da59991ed94f9ba711217b29c1d760badfa6`, from
`lean/ComparatorChallenges/EgyptianFractions.lean`. The source's `lean/LICENSE`
is the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
No source proof is included. Authors: OpenAI (project attribution in lean/formalization.yaml).
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Egyptian expansions with a prescribed denominator

For an odd denominator `m`, add `1 / m` to the telescoping sum of `1 / (i(i+1))`
for `1 ≤ i < m`; all the other denominators are even. For an even denominator
`2a > 2`, halve each unit fraction in an expansion containing `a` and add `1/2`.
The expansion `1/2 + 1/3 + 1/6` supplies the base case.

## References

* OpenAI, *Short Egyptian fractions*, occurrence of an exact denominator,
  `lean/ComparatorChallenges/EgyptianFractions.lean`, lines 85–88 at revision
  `3344da59991ed94f9ba711217b29c1d760badfa6`.
-/

namespace EgyptianFraction

open scoped BigOperators

private def consecutiveProduct (i : ℕ) : ℕ := (i + 1) * (i + 2)

private theorem consecutiveProduct_strictMono : StrictMono consecutiveProduct := by
  intro a b hab
  dsimp only [consecutiveProduct]
  exact (Nat.mul_lt_mul_of_pos_right (by omega : a + 1 < b + 1) (by omega : 0 < a + 2)).trans_le
    (Nat.mul_le_mul_left (b + 1) (by omega))

private theorem consecutiveProduct_even (i : ℕ) : Even (consecutiveProduct i) := by
  unfold consecutiveProduct
  rcases Nat.even_or_odd (i + 1) with ⟨j, hj⟩ | ⟨j, hj⟩
  · exact ⟨j * (i + 2), by rw [hj, Nat.add_mul]⟩
  · refine ⟨(i + 1) * (j + 1), ?_⟩
    rw [show i + 2 = (j + 1) + (j + 1) by omega, Nat.mul_add]

private theorem sum_consecutiveProduct (k : ℕ) :
    (∑ i ∈ Finset.range k, (1 : ℚ) / consecutiveProduct i) = 1 - 1 / (k + 1 : ℚ) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, consecutiveProduct]
    push_cast
    have h₁ : (k : ℚ) + 1 ≠ 0 := by positivity
    have h₂ : (k : ℚ) + 2 ≠ 0 := by positivity
    rw [show (k : ℚ) + 1 + 1 = (k : ℚ) + 2 by ring]
    field_simp [h₁, h₂]
    ring

private theorem exists_denominatorFinset (m : ℕ) (hm : 2 ≤ m) :
    ∃ s : Finset ℕ, (∀ a ∈ s, 2 ≤ a) ∧ (∑ a ∈ s, (1 : ℚ) / a) = 1 ∧ m ∈ s := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h₂ : m = 2
    · subst m
      refine ⟨{2, 3, 6}, by decide, ?_, by decide⟩
      norm_num [Finset.sum_insert]
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | hodd
    · have hk₂ : 2 ≤ k := by omega
      obtain ⟨s, hs, hsum, hmem⟩ := ih k (by omega) hk₂
      let e : ℕ ↪ ℕ := ⟨fun a => 2 * a, fun a b h => by
        change 2 * a = 2 * b at h
        omega⟩
      have hnot : 2 ∉ s.map e := by
        intro h
        obtain ⟨a, ha, he⟩ := Finset.mem_map.mp h
        change 2 * a = 2 at he
        have := hs a ha
        omega
      refine ⟨insert 2 (s.map e), ?_, ?_, Finset.mem_insert_of_mem ?_⟩
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact le_rfl
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
        change 2 ≤ 2 * b
        have := hs b hb
        omega
      · rw [Finset.sum_insert hnot, Finset.sum_map]
        have half (a : ℕ) (ha : a ∈ s) : (1 : ℚ) / e a = (1 / 2) * (1 / (a : ℚ)) := by
          change (1 : ℚ) / ((2 * a : ℕ) : ℚ) = _
          push_cast
          have hne : (a : ℚ) ≠ 0 := by
            exact_mod_cast (show a ≠ 0 by have := hs a ha; omega)
          field_simp [hne]
        rw [Finset.sum_congr rfl half, ← Finset.mul_sum, hsum]
        norm_num
      · exact Finset.mem_map.mpr ⟨k, hmem, by change 2 * k = m; omega⟩
    · let e : ℕ ↪ ℕ := ⟨consecutiveProduct, consecutiveProduct_strictMono.injective⟩
      let s := (Finset.range (m - 1)).map e
      have hnot : m ∉ s := by
        intro h
        obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
        change consecutiveProduct i = m at hi
        obtain ⟨j, hj⟩ := consecutiveProduct_even i
        obtain ⟨k, hk⟩ := hodd
        omega
      refine ⟨insert m s, ?_, ?_, Finset.mem_insert_self _ _⟩
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact hm
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
        change 2 ≤ (i + 1) * (i + 2)
        calc
          2 ≤ i + 2 := by omega
          _ ≤ (i + 1) * (i + 2) := by
            simpa only [one_mul] using Nat.mul_le_mul_right (i + 2) (show 1 ≤ i + 1 by omega)
      · rw [Finset.sum_insert hnot]
        change (1 : ℚ) / m + ∑ a ∈ (Finset.range (m - 1)).map e, (1 : ℚ) / a = 1
        rw [Finset.sum_map]
        change (1 : ℚ) / m + ∑ a ∈ Finset.range (m - 1), (1 : ℚ) / consecutiveProduct a = 1
        rw [sum_consecutiveProduct, ← Nat.cast_add_one, show m - 1 + 1 = m by omega]
        ring

/-- **Occurrence of a prescribed denominator in an Egyptian expansion of one.**
For every integer $m\ge2$, some finite strictly increasing tuple of positive integer
denominators has reciprocal sum $1$ and contains $m$.

Source: [*Short Egyptian fractions*, occurrence of an exact denominator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/EgyptianFractions.lean#L85-L88).

Sources: The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source. -/
public theorem exists_expansion_one_with_denominator (m : ℕ) (hm : 2 ≤ m) :
    ∃ k : ℕ, ∃ n : Fin k → ℕ, (∀ i, 1 ≤ n i) ∧ StrictMono n ∧
      (∑ i : Fin k, (1 : ℚ) / n i) = 1 ∧ ∃ i, n i = m := by
  obtain ⟨s, hs, hsum, hmem⟩ := exists_denominatorFinset m hm
  let e := s.orderEmbOfFin rfl
  refine ⟨s.card, e, fun i => (hs _ (s.orderEmbOfFin_mem rfl i)).trans' (by decide),
    e.strictMono, ?_, ?_⟩
  · calc
      (∑ i : Fin s.card, (1 : ℚ) / e i) =
          ∑ a ∈ (Finset.univ : Finset (Fin s.card)).map e.toEmbedding, (1 : ℚ) / a :=
        (Finset.sum_map _ e.toEmbedding (fun a : ℕ => (1 : ℚ) / a)).symm
      _ = 1 := by
        rw [show Finset.univ.map e.toEmbedding = s from s.map_orderEmbOfFin_univ rfl, hsum]
  · have hm' : m ∈ Set.range e := by
      rw [show Set.range e = (s : Set ℕ) from s.range_orderEmbOfFin rfl]
      exact hmem
    exact hm'

end EgyptianFraction
