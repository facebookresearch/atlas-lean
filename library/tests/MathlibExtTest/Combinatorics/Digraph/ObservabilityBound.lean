/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Digraph.FiniteDAG
import MathlibExt.Combinatorics.Digraph.ObservabilityBound

import Mathlib.Tactic

/-!
# The observability of a feedback graph: tests

* No vertex: both sides of both bounds are `0`. Zero weights: both sums are `0`.
* One vertex with `p ≥ 0` and `c > 0`: `p / (p + c) ≤ log (1 + p / c)`.
* The directed cycle `0 → 1 → 2 → 0` with the weights `(2, 0, 1)` and `c = 1` has independence
  number `1`. The sum of item 1 is `1` and is at most `log 4`; the sum of item 2 for `m = 3` is
  `7/4` and is at most `3 log 2`.
* The transitive tournament with the ratio `2` and `c = 1`: `1 + s = 2 ^ n`, the sum is `n / 2`, and
  `n / 2 ≤ n log 2 ≤ n`.
* For `s = c > 0` some transitive tournament and positive weights have a sum above `(log 2) / 2`.
-/

open Finset _root_.Digraph

namespace MathlibExtTest.Combinatorics.Digraph.ObservabilityBound

/-- **No vertex.** The independence number is `0`, and for both items of the theorem the two sides
are `0`. -/
example (G : Digraph (Fin 0)) [DecidableRel G.Adj] (p : Fin 0 → ℝ) {c : ℝ} (hc : 0 < c) :
    G.toSimpleGraphInclusive.indepNum = 0 ∧ ∑ i, p i / (p i + G.inWeight p i + c) = 0 ∧
      ∑ i, p i / (p i + G.inWeight p i + c) ≤ 0 ∧
      ∑ i, p i / (p i / 1 + G.inWeight p i / 1 + c) ≤ 0 := by
  have h : G.toSimpleGraphInclusive.indepNum = 0 := by
    obtain ⟨s, hs⟩ := G.toSimpleGraphInclusive.exists_isNIndepSet_indepNum
    rw [← hs.card_eq, card_eq_zero]
    exact Subsingleton.elim _ _
  obtain ⟨h1, h2⟩ := G.sum_div_le_indepNum_mul_log (p := p) (fun v ↦ v.elim0) hc
  have h3 := h2 1 one_pos (by simp)
  rw [h] at h1 h3
  exact ⟨h, by simp, h1.trans_eq (by simp), h3.trans_eq (by simp)⟩

/-- **Zero weights.** For `c > 0` both sums are `0`. The first bound is `0 ≤ 0`; the second, for
`m = 1`, is `0 ≤ α log (1 + 1 / (α c))`, with right side zero on the empty graph. -/
example {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] {c : ℝ}
    (hc : 0 < c) :
    ∑ i, (0 : ℝ) / (0 + G.inWeight (fun _ ↦ 0) i + c) = 0 ∧
      ∑ i, (0 : ℝ) / (0 + G.inWeight (fun _ ↦ 0) i + c) ≤ 0 ∧
      ∑ i, (0 : ℝ) / (0 / 1 + G.inWeight (fun _ ↦ 0) i / 1 + c) ≤
        1 * G.toSimpleGraphInclusive.indepNum *
          Real.log (1 + 1 / (G.toSimpleGraphInclusive.indepNum * c)) := by
  have h := G.sum_div_le_indepNum_mul_log (p := fun _ ↦ 0) (fun _ ↦ le_rfl) hc
  exact ⟨by simp, h.1.trans_eq (by simp), h.2 1 one_pos (by simp)⟩

/-- **One vertex.** For `p ≥ 0` and `c > 0`, the bound is `p / (p + c) ≤ log (1 + p / c)`. -/
example {p c : ℝ} (hp : 0 ≤ p) (hc : 0 < c) : p / (p + c) ≤ Real.log (1 + p / c) := by
  have h := ((transitiveTournament 1).sum_div_le_indepNum_mul_log (p := fun _ ↦ p)
    (fun _ ↦ hp) hc).1
  rw [(observability_transitiveTournament one_pos).1 0] at h
  simpa [Digraph.inWeight, transitiveTournament] using h

instance : DecidableRel cycle3.Adj := fun j i ↦ inferInstanceAs (Decidable (i = j + 1))

/-- Any two distinct vertices of the cycle are joined by an arc, so its independence number is
`1`. -/
theorem indepNum_cycle : cycle3.toSimpleGraphInclusive.indepNum = 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := cycle3.toSimpleGraphInclusive.exists_isNIndepSet_indepNum
    rw [← hs.card_eq, card_le_one]
    intro a ha b hb
    by_contra hab
    have hadj : cycle3.toSimpleGraphInclusive.Adj a b := by
      simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, cycle3]
      have h : ∀ x y : Fin 3, x ≠ y → y = x + 1 ∨ x = y + 1 := by decide
      exact ⟨hab, h a b hab⟩
    exact hs.isIndepSet (mem_coe.2 ha) (mem_coe.2 hb) hab hadj
  · have := (show cycle3.toSimpleGraphInclusive.IsIndepSet ({0} : Finset (Fin 3)) by
      simp [SimpleGraph.IsIndepSet]).card_le_indepNum
    simpa using this

/-- The weights of the arcs into the three vertices are `1`, `2` and `0`. -/
theorem inWeight_cycle :
    cycle3.inWeight ![2, 0, 1] 0 = 1 ∧ cycle3.inWeight ![2, 0, 1] 1 = 2 ∧
      cycle3.inWeight ![2, 0, 1] 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [Digraph.inWeight, sum_filter, Fin.sum_univ_three] <;> simp [cycle3]

/-- **The directed cycle, item 1.** The sum is `1`, at most `log 4`. -/
theorem cycle_first :
    ∑ i, (![2, 0, 1] : Fin 3 → ℝ) i /
        ((![2, 0, 1] : Fin 3 → ℝ) i + cycle3.inWeight ![2, 0, 1] i + 1) = 1 ∧
      (1 : ℝ) ≤ Real.log 4 := by
  have h1 : ∑ i, (![2, 0, 1] : Fin 3 → ℝ) i /
      ((![2, 0, 1] : Fin 3 → ℝ) i + cycle3.inWeight ![2, 0, 1] i + 1) = 1 := by
    rw [Fin.sum_univ_three, inWeight_cycle.1, inWeight_cycle.2.1, inWeight_cycle.2.2]
    norm_num
  have h := (cycle3.sum_div_le_indepNum_mul_log (p := ![2, 0, 1])
    (fun v ↦ by fin_cases v <;> norm_num) one_pos).1
  rw [h1, indepNum_cycle, Fin.sum_univ_three] at h
  norm_num at h
  exact ⟨h1, h⟩

/-- **The directed cycle, item 2 with `m = 3`.** The sum is `7/4`, at most `3 log 2`. -/
theorem cycle_second :
    ∑ i, (![2, 0, 1] : Fin 3 → ℝ) i /
        ((![2, 0, 1] : Fin 3 → ℝ) i / 3 + cycle3.inWeight ![2, 0, 1] i / 3 + 1) = 7 / 4 ∧
      (7 / 4 : ℝ) ≤ 3 * Real.log 2 := by
  have h1 : ∑ i, (![2, 0, 1] : Fin 3 → ℝ) i /
      ((![2, 0, 1] : Fin 3 → ℝ) i / 3 + cycle3.inWeight ![2, 0, 1] i / 3 + 1) = 7 / 4 := by
    rw [Fin.sum_univ_three, inWeight_cycle.1, inWeight_cycle.2.1, inWeight_cycle.2.2]
    norm_num
  have h := (cycle3.sum_div_le_indepNum_mul_log (p := ![2, 0, 1])
    (fun v ↦ by fin_cases v <;> norm_num) one_pos).2 3 (by norm_num)
    (by rw [Fin.sum_univ_three]; norm_num)
  rw [h1, indepNum_cycle] at h
  norm_num at h
  exact ⟨h1, h⟩

/-- **The transitive tournament with the ratio `2` and `c = 1`.** The total weight is `2 ^ n - 1`,
the sum is `n / 2`, and it lies between `(n log 2) / 2` and `n log 2`. -/
theorem tournament_two (n : ℕ) :
    let p : Fin n → ℝ := fun i ↦ 2 ^ (i : ℕ)
    let Q := ∑ i, p i / (p i + (transitiveTournament n).inWeight p i + 1)
    1 + ∑ i, p i = 2 ^ n ∧ Q = n / 2 ∧ Q ≤ n * Real.log 2 ∧ n * Real.log 2 ≤ 2 * Q := by
  have h := (observability_transitiveTournament one_pos).2.1 n 2 one_lt_two
  norm_num at h
  intro p Q
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, by simp only [Q, p, h2]; ring, by simpa [h1, Real.log_pow] using h3,
    by simpa [h1, Real.log_pow] using h4⟩

/-- **Half the bound at `s = c > 0`.** For every `c > 0` some transitive tournament and positive
weights of total `c` have a sum above `(log 2) / 2`. -/
example {c : ℝ} (hc : 0 < c) : ∃ (n : ℕ) (p : Fin (n + 1) → ℝ), (∀ i, 0 < p i) ∧ ∑ i, p i = c ∧
    1 / 2 * Real.log 2 <
      ∑ i, p i / (p i + (transitiveTournament (n + 1)).inWeight p i + c) := by
  obtain ⟨n, p, hp, hs, h⟩ := (observability_transitiveTournament hc).2.2 1 (1 / 2) one_pos
    (by norm_num)
  exact ⟨n, p, hp, by rw [hs, one_mul], by rwa [one_add_one_eq_two] at h⟩

end MathlibExtTest.Combinatorics.Digraph.ObservabilityBound
