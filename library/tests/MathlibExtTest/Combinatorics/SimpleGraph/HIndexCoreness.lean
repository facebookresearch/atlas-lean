/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.SimpleGraph.HIndexCoreness

/-! # Examples of the H-operator, the n-order H-index, cores, coreness and shell index -/

open Finset SimpleGraph

/-! ### The H-operator -/

-- The citation record `(3, 0, 6, 1, 5)`: three values are at least `3`, but not four at least `4`.
example : (univ : Finset (Fin 5)).hIndex ![3, 0, 6, 1, 5] = 3 := by
  rw [hIndex_eq_iff]
  have h3 : (univ.filter fun j : Fin 5 => ((3 : ℕ) : ℝ) ≤ ![3, 0, 6, 1, 5] j) = {0, 2, 4} := by
    ext j; fin_cases j <;> norm_num
  have h4 : (univ.filter fun j : Fin 5 => ((3 + 1 : ℕ) : ℝ) ≤ ![3, 0, 6, 1, 5] j) = {2, 4} := by
    ext j; fin_cases j <;> norm_num
  rw [h3, h4]
  decide

-- Real values: `(2.5, 2.5, 0.7)` has two values at least `2` but no value at least `3`.
example : (univ : Finset (Fin 3)).hIndex ![2.5, 2.5, 0.7] = 2 := by
  rw [hIndex_eq_iff]
  have h2 : (univ.filter fun j : Fin 3 => ((2 : ℕ) : ℝ) ≤ ![2.5, 2.5, 0.7] j) = {0, 1} := by
    ext j; fin_cases j <;> norm_num
  have h3 : (univ.filter fun j : Fin 3 => ((2 + 1 : ℕ) : ℝ) ≤ ![2.5, 2.5, 0.7] j) = ∅ := by
    ext j; fin_cases j <;> norm_num
  rw [h2, h3]
  decide

-- Negative values: no value is at least `1`.
example : (univ : Finset (Fin 2)).hIndex ![-1, -3] = 0 := by
  rw [hIndex_eq_iff]
  have h1 : (univ.filter fun j : Fin 2 => ((0 + 1 : ℕ) : ℝ) ≤ ![-1, -3] j) = ∅ := by
    ext j; fin_cases j <;> norm_num
  rw [h1]
  simp

-- The empty family.
example (x : ℕ → ℝ) : (∅ : Finset ℕ).hIndex x = 0 :=
  hIndex_empty

/-! ### A tree: the spider with centre `0`, legs `0 - 1 - 4` and `0 - 2 - 5`, and leaf `3` -/

/-- The edges of the spider, each listed once. -/
def spiderRel : Fin 6 → Fin 6 → Bool
  | 0, 1 | 0, 2 | 0, 3 | 1, 4 | 2, 5 => true
  | _, _ => false

/-- The spider graph. -/
def spider : SimpleGraph (Fin 6) := SimpleGraph.fromRel fun a b => spiderRel a b

instance : DecidableRel spider.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ (spiderRel a b ∨ spiderRel b a)))

theorem spider_degree : (spider.degree ·) = ![3, 2, 2, 1, 1, 1] := by
  funext i; fin_cases i <;> decide

theorem spider_iteratedHIndex_one : spider.iteratedHIndex 1 = ![2, 1, 1, 1, 1, 1] := by
  funext i
  rw [iteratedHIndex_succ, hIndex_natCast]
  simp only [iteratedHIndex_zero]
  fin_cases i <;> decide

theorem spider_iteratedHIndex_two : spider.iteratedHIndex 2 = ![1, 1, 1, 1, 1, 1] := by
  funext i
  rw [iteratedHIndex_succ, hIndex_natCast, spider_iteratedHIndex_one]
  fin_cases i <;> decide

-- Every vertex of the spider has a neighbour, so the whole vertex set is the `1`-core.
theorem spider_kCore_one : spider.kCore 1 = Set.univ := by
  refine Set.eq_univ_of_forall fun v =>
    Set.subset_sUnion_of_mem (fun w _ => ?_) (Set.mem_univ v)
  rw [Set.inter_univ, Set.ncard_eq_toFinset_card']
  fin_cases w <;> decide

theorem spider_coreness (i : Fin 6) : spider.coreness i = 1 := by
  refine le_antisymm ((spider.coreness_le_iteratedHIndex 2 i).trans ?_) ?_
  · rw [spider_iteratedHIndex_two]; fin_cases i <;> decide
  · rw [le_coreness_iff, spider_kCore_one]; trivial

-- Non-vacuity: at the centre, the degree `3`, the H-index `2` and the coreness `1` all differ,
-- and the sequence reaches the coreness at order `2`.
example : spider.iteratedHIndex 0 0 = 3 ∧ spider.iteratedHIndex 1 0 = 2 ∧
    spider.iteratedHIndex 2 0 = 1 ∧ spider.coreness 0 = 1 ∧ spider.shellIndex 0 = 1 := by
  refine ⟨by decide, by rw [spider_iteratedHIndex_one]; rfl, by rw [spider_iteratedHIndex_two]; rfl,
    spider_coreness 0, (spider.coreness_eq_shellIndex 0).symm.trans (spider_coreness 0)⟩

-- A tree has an empty `2`-core.
example : spider.kCore 2 = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun v hv => ?_
  have h := le_iteratedHIndex_of_mem_kCore 2 hv
  rw [spider_iteratedHIndex_two] at h
  fin_cases v <;> simp at h

-- The main theorem at the centre.
example : Antitone (spider.iteratedHIndex · 0) ∧
    (∃ N, ∀ n ≥ N, spider.iteratedHIndex n 0 = 1) := by
  have h := spider.iteratedHIndex_antitone_eventually_eq_coreness 0
  obtain ⟨N, hN⟩ := h.2.1
  exact ⟨h.1, N, fun n hn => (hN n hn).trans (spider_coreness 0)⟩

/-! ### The paw: a triangle `0, 1, 2` with a pendant vertex `3` at `0` -/

/-- The edges of the paw, each listed once. -/
def pawRel : Fin 4 → Fin 4 → Bool
  | 0, 1 | 0, 2 | 1, 2 | 0, 3 => true
  | _, _ => false

/-- The paw graph. -/
def paw : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun a b => pawRel a b

instance : DecidableRel paw.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ (pawRel a b ∨ pawRel b a)))

-- The triangle is the `2`-core: the pendant vertex has degree `1`.
theorem paw_kCore_two : paw.kCore 2 = {0, 1, 2} := by
  apply Set.Subset.antisymm
  · intro v hv
    have h := le_degree_of_mem_kCore hv
    fin_cases v
    · simp
    · simp
    · simp
    · exact absurd h (by decide)
  · refine Set.subset_sUnion_of_mem fun w hw => ?_
    have : ({0, 1, 2} : Set (Fin 4)) = ↑({0, 1, 2} : Finset (Fin 4)) := by simp
    rw [this, ← coe_neighborFinset, ← coe_inter, Set.ncard_coe_finset]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl <;> decide

theorem paw_coreness : paw.coreness = ![2, 2, 2, 1] := by
  funext i
  have h1 : paw.iteratedHIndex 1 = ![2, 2, 2, 1] := by
    funext j
    rw [iteratedHIndex_succ, hIndex_natCast]
    simp only [iteratedHIndex_zero]
    fin_cases j <;> decide
  refine le_antisymm ((paw.coreness_le_iteratedHIndex 1 i).trans_eq (by rw [h1])) ?_
  fin_cases i
  · exact le_coreness_iff.2 (paw_kCore_two ▸ by simp)
  · exact le_coreness_iff.2 (paw_kCore_two ▸ by simp)
  · exact le_coreness_iff.2 (paw_kCore_two ▸ by simp)
  · exact le_coreness_iff.2 (by
      refine Set.subset_sUnion_of_mem (t := Set.univ) (fun w _ => ?_) (Set.mem_univ _)
      rw [Set.inter_univ, Set.ncard_eq_toFinset_card']
      fin_cases w <;> decide)

example : paw.shellIndex 3 = 1 :=
  (paw.coreness_eq_shellIndex 3).symm.trans (by rw [paw_coreness]; rfl)

/-! ### An isolated vertex -/

-- With no neighbours, all indices, the coreness and the shell index are `0`.
example (n : ℕ) : (⊥ : SimpleGraph (Fin 2)).iteratedHIndex n 0 = 0 ∧
    (⊥ : SimpleGraph (Fin 2)).coreness 0 = 0 ∧ (⊥ : SimpleGraph (Fin 2)).shellIndex 0 = 0 := by
  have hdeg : (⊥ : SimpleGraph (Fin 2)).iteratedHIndex n 0 = 0 := by
    cases n with
    | zero => simp
    | succ n => rw [iteratedHIndex_succ, neighborFinset_bot, hIndex_empty]
  have hc : (⊥ : SimpleGraph (Fin 2)).coreness 0 = 0 :=
    Nat.le_zero.1 (hdeg ▸ (⊥ : SimpleGraph (Fin 2)).coreness_le_iteratedHIndex n 0)
  exact ⟨hdeg, hc, (coreness_eq_shellIndex _ 0).symm.trans hc⟩
