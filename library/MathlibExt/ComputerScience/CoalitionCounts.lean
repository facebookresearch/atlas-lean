/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases


/-!
# Coalition counts

Weight-and-size bins count labeled coalitions excluding a distinguished player,
with natural-number weights, including zero. `coalitionCount_spec` records their
partition, bounds, total count, attainability, and the tables for weights `(2, 1, 1)`.
The proof counts fibers of size and weight and checks the finite tables.

Sources: Staudacher et al., *Computing power indices for weighted voting games
via dynamic programming*, Operations Research and Decisions 31(2) (2021), §3,
Theorem 2 (p. 129) and proof of Theorem 4 (p. 132),
https://real.mtak.hu/138847/1/157620-20published.pdf;
T. Matsui and Y. Matsui, *A survey of algorithms for calculating power indices
of weighted majority games*, Journal of the Operations Research Society of
Japan 43(1) (2000), §2 (p. 72) and §5.2 (pp. 78–79),
https://orsj.org/wp-content/or-archives50/pdf/e_mag/Vol.43_01_071.pdf.
-/

open scoped BigOperators

namespace CoalitionCounts

/-- Coalitions of the players other than `i` with weight `x` and size `c`. -/
public def coalitionBin {n : ℕ} (w : Fin n → ℕ) (i : Fin n) (x c : ℕ) :
    Finset (Finset (Fin n)) :=
  ((Finset.univ.erase i).powerset).filter (fun S => S.card = c ∧ ∑ j ∈ S, w j = x)

/-- The number of labeled coalitions in the weight-and-size bin `(x, c)`. -/
public def coalitionCount {n : ℕ} (w : Fin n → ℕ) (i : Fin n) (x c : ℕ) : ℕ :=
  (coalitionBin w i x c).card

private theorem mem_coalitionBin {n : ℕ} (w : Fin n → ℕ) (i : Fin n) (x c : ℕ)
    (S : Finset (Fin n)) :
    S ∈ coalitionBin w i x c ↔
      S ⊆ Finset.univ.erase i ∧ S.card = c ∧ ∑ j ∈ S, w j = x := by
  simp [coalitionBin]

private theorem size_lt {n : ℕ} (i : Fin n) (S : Finset (Fin n))
    (hS : S ⊆ Finset.univ.erase i) : S.card < n := by
  have h := Finset.card_erase_lt_of_mem (Finset.mem_univ i)
  exact lt_of_le_of_lt (Finset.card_le_card hS) (by simpa using h)

private theorem weight_le {n : ℕ} (w : Fin n → ℕ) (i : Fin n)
    (S : Finset (Fin n)) (hS : S ⊆ Finset.univ.erase i) :
    ∑ j ∈ S, w j ≤ ∑ j ∈ Finset.univ.erase i, w j := by
  exact Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => Nat.zero_le _)

private theorem count_singleton {n : ℕ} (w : Fin n → ℕ) (i : Fin n) (x : ℕ) :
    coalitionCount w i x 1 =
      ((Finset.univ.erase i).filter (fun j => w j = x)).card := by
  have hbin : coalitionBin w i x 1 =
      ((Finset.univ.erase i).filter (fun j => w j = x)).image (fun j => {j}) := by
    ext S
    rw [mem_coalitionBin, Finset.mem_image]
    constructor
    · rintro ⟨hS, hc, hw⟩
      obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hc
      exact ⟨j, Finset.mem_filter.mpr ⟨hS (by simp), by simpa using hw⟩, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      rcases Finset.mem_filter.mp hj with ⟨hj, hw⟩
      exact ⟨Finset.singleton_subset_iff.mpr hj, by simp, by simpa using hw⟩
  rw [coalitionCount, hbin]
  exact Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_injective h)

private theorem count_zero {n : ℕ} (w : Fin n → ℕ) (i : Fin n) :
    coalitionCount w i 0 0 = 1 := by
  have hbin : coalitionBin w i 0 0 = {∅} := by
    ext S
    simp only [mem_coalitionBin, Finset.mem_singleton, Finset.card_eq_zero]
    constructor
    · rintro ⟨_, rfl, _⟩
      rfl
    · rintro rfl
      simp
  simp [coalitionCount, hbin]

private theorem count_size {n : ℕ} (w : Fin n → ℕ) (i : Fin n)
    (x c : ℕ) (hc : n ≤ c) : coalitionCount w i x c = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro S hS
  rcases (mem_coalitionBin w i x c S).mp hS with ⟨hS, hcard, _⟩
  have := size_lt i S hS
  omega

private theorem count_weight {n : ℕ} (w : Fin n → ℕ) (i : Fin n)
    (x c : ℕ) (hx : (∑ j ∈ Finset.univ.erase i, w j) < x) :
    coalitionCount w i x c = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro S hS
  rcases (mem_coalitionBin w i x c S).mp hS with ⟨hS, _, hw⟩
  have := weight_le w i S hS
  omega

private theorem total_count {n : ℕ} (w : Fin n → ℕ) (i : Fin n) :
    (∑ x ∈ Finset.range ((∑ j ∈ Finset.univ.erase i, w j) + 1),
      ∑ c ∈ Finset.range n, coalitionCount w i x c) = 2 ^ (n - 1) := by
  let P := (Finset.univ.erase i).powerset
  let T := ∑ j ∈ Finset.univ.erase i, w j
  have hsize (x : ℕ) :
      ∑ c ∈ Finset.range n, coalitionCount w i x c =
        (P.filter (fun S => ∑ j ∈ S, w j = x)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := Finset.range n)
      (fun S hS => Finset.mem_range.mpr
        (size_lt i S (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)))]
    apply Finset.sum_congr rfl
    intro c _
    unfold coalitionCount
    congr 1
    ext S
    simp [coalitionBin, and_assoc, and_comm]
  simp_rw [hsize]
  rw [← Finset.card_eq_sum_card_fiberwise (f := fun S => ∑ j ∈ S, w j)
    (s := P) (t := Finset.range (T + 1))
    (fun S hS => Finset.mem_range.mpr (Nat.lt_succ_of_le
      (weight_le w i S (Finset.mem_powerset.mp hS))))]
  simp [P, Finset.card_erase_of_mem]

private def w3 : Fin 3 → ℕ := fun j => if j = 0 then 2 else 1

private theorem table (x c : ℕ) :
    coalitionCount w3 0 x c =
      (if x = 0 ∧ c = 0 then 1 else if x = 1 ∧ c = 1 then 2
        else if x = 2 ∧ c = 2 then 1 else 0) ∧
    coalitionCount w3 1 x c =
      (if (x = 0 ∧ c = 0) ∨ (x = 1 ∧ c = 1) ∨
          (x = 2 ∧ c = 1) ∨ (x = 3 ∧ c = 2) then 1 else 0) ∧
    coalitionCount w3 2 x c = coalitionCount w3 1 x c := by
  by_cases hc : c < 3
  · by_cases hx : x ≤ 3
    · interval_cases x <;> interval_cases c <;> decide
    · have hz (i : Fin 3) : coalitionCount w3 i x c = 0 := by
        apply count_weight
        have ht : (∑ j ∈ Finset.univ.erase i, w3 j) ≤ 3 := by
          fin_cases i <;> decide
        omega
      simp only [hz]
      have h0 : x ≠ 0 := by omega
      have h1 : x ≠ 1 := by omega
      have h2 : x ≠ 2 := by omega
      have h3 : x ≠ 3 := by omega
      simp [h0, h1, h2, h3]
  · have hz (i : Fin 3) : coalitionCount w3 i x c = 0 := count_size w3 i x c (by omega)
    simp only [hz]
    have h0 : c ≠ 0 := by omega
    have h1 : c ≠ 1 := by omega
    have h2 : c ≠ 2 := by omega
    simp [h0, h1, h2]

/-- Coalition counts by size and weight excluding one player. The players `Fin n`
represent the labels `1, …, n`, with natural-number weights, including zero.
The distinguished player `i : Fin n` supplies the nonempty player population.
Every coalition belongs to exactly its own weight-and-size bin; equal weights
preserve distinct players and hence singleton multiplicity. The `(0, 0)` bin contains just
the empty coalition and has count one, a bin has count zero if its size is at least `n` or its
weight exceeds the sum of the weights of the players other than `i`, the total count is
`2 ^ (n - 1)`, and a weight is attainable exactly when a bin at that weight is nonempty. The final
conjunct gives the complete tables for weights `(2, 1, 1)`: excluding the player of weight `2`, the
nonzero counts are `H(0, 0) = 1`, `H(1, 1) = 2` and `H(2, 2) = 1`; excluding either player of weight
`1`, they are `H(0, 0) = H(1, 1) = H(2, 1) = H(3, 2) = 1`.

Sources: Staudacher et al., *Computing power indices for weighted voting games
via dynamic programming*, Operations Research and Decisions 31(2) (2021), §3,
Theorem 2 (p. 129) and proof of Theorem 4 (p. 132),
https://real.mtak.hu/138847/1/157620-20published.pdf;
T. Matsui and Y. Matsui, *A survey of algorithms for calculating power indices
of weighted majority games*, Journal of the Operations Research Society of
Japan 43(1) (2000), §2 (p. 72) and §5.2 (pp. 78–79),
https://orsj.org/wp-content/or-archives50/pdf/e_mag/Vol.43_01_071.pdf. -/
public theorem coalitionCount_spec :
    (∀ (n : ℕ) (w : Fin n → ℕ) (i : Fin n),
      (∀ x c : ℕ,
        coalitionCount w i x c =
          (((Finset.univ.erase i).powerset).filter
            (fun S => S.card = c ∧ ∑ j ∈ S, w j = x)).card ∧
        ∀ S : Finset (Fin n),
          S ∈ coalitionBin w i x c ↔
            S ⊆ Finset.univ.erase i ∧ S.card = c ∧ ∑ j ∈ S, w j = x) ∧
      (∀ S ∈ (Finset.univ.erase i).powerset,
        ∃! p : ℕ × ℕ, S ∈ coalitionBin w i p.1 p.2) ∧
      (∀ x : ℕ, coalitionCount w i x 1 =
        ((Finset.univ.erase i).filter (fun j => w j = x)).card) ∧
      coalitionCount w i 0 0 = 1 ∧
      (∀ x c : ℕ, n ≤ c → coalitionCount w i x c = 0) ∧
      (∀ x c : ℕ, (∑ j ∈ Finset.univ.erase i, w j) < x →
        coalitionCount w i x c = 0) ∧
      (∑ x ∈ Finset.range ((∑ j ∈ Finset.univ.erase i, w j) + 1),
        ∑ c ∈ Finset.range n, coalitionCount w i x c) = 2 ^ (n - 1) ∧
      (∀ x : ℕ,
        (∃ S : Finset (Fin n), S ⊆ Finset.univ.erase i ∧ ∑ j ∈ S, w j = x) ↔
          ∃ c : ℕ, 0 < coalitionCount w i x c)) ∧
    (let w : Fin 3 → ℕ := fun j => if j = 0 then 2 else 1
     ∀ x c : ℕ,
       coalitionCount w 0 x c =
         (if x = 0 ∧ c = 0 then 1 else if x = 1 ∧ c = 1 then 2
          else if x = 2 ∧ c = 2 then 1 else 0) ∧
       coalitionCount w 1 x c =
         (if (x = 0 ∧ c = 0) ∨ (x = 1 ∧ c = 1) ∨
             (x = 2 ∧ c = 1) ∨ (x = 3 ∧ c = 2) then 1 else 0) ∧
       coalitionCount w 2 x c = coalitionCount w 1 x c) := by
  constructor
  · intro n w i
    refine ⟨?_, ?_, count_singleton w i, count_zero w i,
      count_size w i, count_weight w i, total_count w i, ?_⟩
    · intro x c
      exact ⟨rfl, mem_coalitionBin w i x c⟩
    · intro S hS
      refine ⟨(∑ j ∈ S, w j, S.card), ?_, ?_⟩
      · exact (mem_coalitionBin w i _ _ S).mpr ⟨Finset.mem_powerset.mp hS, rfl, rfl⟩
      · intro p hp
        rcases (mem_coalitionBin w i _ _ S).mp hp with ⟨_, hc, hx⟩
        exact Prod.ext hx.symm hc.symm
    · intro x
      constructor
      · rintro ⟨S, hS, hx⟩
        exact ⟨S.card, Finset.card_pos.mpr
          ⟨S, (mem_coalitionBin w i x S.card S).mpr ⟨hS, rfl, hx⟩⟩⟩
      · rintro ⟨c, hc⟩
        obtain ⟨S, hS⟩ := Finset.card_pos.mp hc
        rcases (mem_coalitionBin w i x c S).mp hS with ⟨hS, _, hx⟩
        exact ⟨S, hS, hx⟩
  · exact table

end CoalitionCounts
