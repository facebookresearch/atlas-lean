/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ComputerScience.CoalitionCounts
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Pivotal coalitions of each size from coalition counts

In a weighted majority game, player `i` is critical for a coalition `S` when `i ∈ S`, `S` is
winning and `S.erase i` is losing. For a quota `q` with `W < 2 * q` and `q ≤ W`, where `W` is the
total weight, and for `1 ≤ c ≤ n`, removing `i` is a bijection from the coalitions of size `c` for
which `i` is critical onto the coalitions of the other players of size `c - 1` whose weight lies
between `q - w i` and `q - 1`, so the number `pivotalCount w i q c` of the former is a sum of
coalition counts (`CoalitionCounts.coalitionCount`) over those weights.

## Main definitions

* `PivotalCoalitions.pivotalBin`, `PivotalCoalitions.pivotalCount`: the coalitions of a given size
  for which a player is critical, and their number.

## Main results

* `PivotalCoalitions.pivotalCount_spec`: the bijection, the resulting sum of coalition counts, and
  the size profiles of three small games.
-/

open scoped BigOperators

namespace PivotalCoalitions

/-- Coalitions of size `c` for which player `i` is critical (pivotal): `i ∈ S`,
`S` is winning and `S.erase i` is losing at quota `q`. -/
public def pivotalBin {n : ℕ} (w : Fin n → ℕ) (i : Fin n) (q c : ℕ) :
    Finset (Finset (Fin n)) :=
  (Finset.univ.powerset).filter
    (fun S => S.card = c ∧ i ∈ S ∧ q ≤ ∑ j ∈ S, w j ∧ ∑ j ∈ S.erase i, w j < q)

/-- The number of coalitions of size `c` for which `i` is critical, `ηᵢ(c)`. -/
public def pivotalCount {n : ℕ} (w : Fin n → ℕ) (i : Fin n) (q c : ℕ) : ℕ :=
  (pivotalBin w i q c).card

-- Removing `i` from a coalition for which `i` is critical leaves a coalition of the other
-- players, of one member fewer, whose weight lies in `[q - w i, q - 1]`.
private theorem erase_mem_of_mem_pivotalBin {n : ℕ} {w : Fin n → ℕ} {i : Fin n} {q c : ℕ}
    {S : Finset (Fin n)} (hq : 0 < q) (hS : S ∈ pivotalBin w i q c) :
    S.erase i ∈ ((Finset.univ.erase i).powerset).filter
      (fun T => T.card = c - 1 ∧ q - w i ≤ ∑ j ∈ T, w j ∧ ∑ j ∈ T, w j ≤ q - 1) := by
  simp only [pivotalBin, Finset.mem_filter, Finset.mem_powerset] at hS
  obtain ⟨-, hc, hi, hwin, hlose⟩ := hS
  have hsum := Finset.sum_erase_add S w hi
  refine Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.erase_subset_erase i (Finset.subset_univ S)), ?_, ?_, ?_⟩
  · rw [Finset.card_erase_of_mem hi, hc]
  · omega
  · omega

-- Conversely, adding `i` to such a coalition of the other players gives a coalition of `c`
-- members for which `i` is critical.
private theorem insert_mem_pivotalBin {n : ℕ} {w : Fin n → ℕ} {i : Fin n} {q c : ℕ}
    {T : Finset (Fin n)} (hq : 0 < q) (hc : 1 ≤ c)
    (hT : T ∈ ((Finset.univ.erase i).powerset).filter
      (fun T => T.card = c - 1 ∧ q - w i ≤ ∑ j ∈ T, w j ∧ ∑ j ∈ T, w j ≤ q - 1)) :
    insert i T ∈ pivotalBin w i q c := by
  simp only [Finset.mem_filter, Finset.mem_powerset] at hT
  obtain ⟨hsub, hcard, hlo, hhi⟩ := hT
  have hiT : i ∉ T := fun h => by simpa using hsub h
  simp only [pivotalBin, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨Finset.subset_univ _, ?_, Finset.mem_insert_self i T, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hiT, hcard]
    omega
  · rw [Finset.sum_insert hiT]
    omega
  · rw [Finset.erase_insert hiT]
    omega

-- The weights of the games `[6; 4, 3, 1, 1, 1]` and `[3; 2, 1, 1]` of the size profiles below.
set_option quotPrecheck false in
local notation "w₅" => fun j : Fin 5 => if j = 0 then 4 else if j = 1 then 3 else 1
set_option quotPrecheck false in
local notation "w₃" => fun j : Fin 3 => if j = 0 then 2 else 1

-- A coalition of players of `Fin n` has at most `n` members, so no size above `n` occurs.
private theorem pivotalCount_eq_zero_of_lt {n : ℕ} (w : Fin n → ℕ) (i : Fin n) (q : ℕ) {c : ℕ}
    (hc : n < c) : pivotalCount w i q c = 0 := by
  refine Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun S hS => ?_)
  have hcard := (Finset.mem_filter.mp hS).2.1
  have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
  omega

-- The size profiles of the small games are checked by evaluation for the sizes up to the number of
-- players; larger sizes have no coalitions.
private theorem table541 (c : ℕ) :
    pivotalCount w₅ 0 6 c =
        (if c = 1 then 0 else if c = 2 then 1 else if c = 3 then 6
          else if c = 4 then 4 else 0) ∧
      pivotalCount w₅ 1 6 c =
        (if c = 1 then 0 else if c = 2 then 1 else if c = 3 then 3
          else if c = 4 then 1 else 0) ∧
      pivotalCount w₅ 2 6 c = (if c = 3 then 2 else if c = 4 then 1 else 0) ∧
      pivotalCount w₅ 3 6 c = pivotalCount w₅ 2 6 c ∧
      pivotalCount w₅ 4 6 c = pivotalCount w₅ 2 6 c := by
  rcases Nat.lt_or_ge c 6 with hc | hc
  · interval_cases c <;> decide
  · simp only [pivotalCount_eq_zero_of_lt w₅ _ 6 (show 5 < c by omega)]
    have h1 : c ≠ 1 := by omega
    have h2 : c ≠ 2 := by omega
    have h3 : c ≠ 3 := by omega
    have h4 : c ≠ 4 := by omega
    simp [h1, h2, h3, h4]

private theorem table211 (c : ℕ) :
    pivotalCount w₃ 0 3 c = (if c = 2 then 2 else if c = 3 then 1 else 0) ∧
      pivotalCount w₃ 1 3 c = (if c = 2 then 1 else 0) ∧
      pivotalCount w₃ 2 3 c = pivotalCount w₃ 1 3 c := by
  rcases Nat.lt_or_ge c 4 with hc | hc
  · interval_cases c <;> decide
  · simp only [pivotalCount_eq_zero_of_lt w₃ _ 3 (show 3 < c by omega)]
    have h2 : c ≠ 2 := by omega
    have h3 : c ≠ 3 := by omega
    simp [h2, h3]

private theorem table111 (c : ℕ) (j : Fin 3) :
    pivotalCount (fun _ : Fin 3 => 1) j 2 c = (if c = 2 then 2 else 0) := by
  rcases Nat.lt_or_ge c 4 with hc | hc
  · interval_cases c <;> fin_cases j <;> decide
  · rw [pivotalCount_eq_zero_of_lt _ j 2 (show 3 < c by omega)]
    have h2 : c ≠ 2 := by omega
    simp [h2]

/-- Pivotal coalitions of each size from the coalition counts. The players `Fin n`
represent the labels `1, …, n`, with natural-number weights, including zero; the
distinguished player `i : Fin n` supplies the nonempty player population. At integer
quota `q` with `W / 2 < q ≤ W`, stated as `(∑ j, w j) < 2 * q ∧ q ≤ ∑ j, w j`, a
coalition `S` is winning when `q ≤ w(S)` and losing otherwise; player `i` is critical
(pivotal) for `S` when `i ∈ S`, `S` is winning and `S.erase i` is losing. For `1 ≤ c ≤ n`
the number `ηᵢ(c)` of coalitions of size `c` for which `i` is critical is the sum of the
coalition counts `Hᵢ(x, c - 1)` over `max(0, q - wᵢ) ≤ x ≤ q - 1`, since `S ↦ S.erase i`
is a bijection from those coalitions onto the coalitions `T ⊆ univ.erase i` of size `c - 1`
with `q - wᵢ ≤ w(T) ≤ q - 1`; only entries with `x ≤ q - 1` occur. The final conjuncts give
`η(c)` for `c = 1, …, n`: in `[6; 4, 3, 1, 1, 1]` the vectors `(0, 1, 6, 4, 0)`, `(0, 1, 3, 1, 0)`
and `(0, 0, 2, 1, 0)` for the players of weights `4`, `3` and `1`; in `[3; 2, 1, 1]` the vectors
`(0, 2, 1)` and `(0, 1, 0)`; in `[2; 1, 1, 1]` the vector `(0, 2, 0)` for every player.

Source: Staudacher et al., *Computing power indices for weighted voting games via dynamic
programming*, Operations Research and Decisions 31(2) (2021), §2, Definition 1 (p. 125),
Example 1 (pp. 127–128), and the proof of Theorem 4 (p. 132),
https://real.mtak.hu/138847/1/157620-20published.pdf. The proof gives the size-by-weight
sum for positive integer weights; it does not prove the extension to zero weights. Example 1
gives the five-player game and its critical coalitions. The three size profiles for that game
and the profiles for the two three-player games are evaluations, not tables quoted here.

Source: T. Matsui and Y. Matsui, *A survey of algorithms for calculating power indices of
weighted majority games*, Journal of the Operations Research Society of Japan 43(1) (2000),
§§2–3.1 (pp. 72–73), https://orsj.org/wp-content/or-archives50/pdf/e_mag/Vol.43_01_071.pdf,
for the quota and nonnegative-integer-weight conventions. -/
public theorem pivotalCount_spec :
    (∀ (n : ℕ) (w : Fin n → ℕ) (i : Fin n),
      (∀ (q c : ℕ) (S : Finset (Fin n)),
        S ∈ pivotalBin w i q c ↔
          S.card = c ∧ i ∈ S ∧ q ≤ ∑ j ∈ S, w j ∧ ∑ j ∈ S.erase i, w j < q) ∧
      (∀ (q : ℕ), (∑ j, w j) < 2 * q → q ≤ ∑ j, w j →
        (∀ c : ℕ, 1 ≤ c → c ≤ n →
          pivotalCount w i q c =
            ∑ x ∈ Finset.Ico (q - w i) q,
              CoalitionCounts.coalitionCount w i x (c - 1)) ∧
        ∀ c : ℕ, 1 ≤ c → c ≤ n →
          Finset.image (fun S => S.erase i) (pivotalBin w i q c) =
              ((Finset.univ.erase i).powerset).filter
                (fun T => T.card = c - 1 ∧ q - w i ≤ ∑ j ∈ T, w j ∧
                  ∑ j ∈ T, w j ≤ q - 1) ∧
            ∀ S₁ ∈ pivotalBin w i q c, ∀ S₂ ∈ pivotalBin w i q c,
              S₁.erase i = S₂.erase i → S₁ = S₂)) ∧
    (let w : Fin 5 → ℕ := fun j => if j = 0 then 4 else if j = 1 then 3 else 1
      ∀ c : ℕ,
        pivotalCount w 0 6 c =
          (if c = 1 then 0 else if c = 2 then 1 else if c = 3 then 6
            else if c = 4 then 4 else 0) ∧
        pivotalCount w 1 6 c =
          (if c = 1 then 0 else if c = 2 then 1 else if c = 3 then 3
            else if c = 4 then 1 else 0) ∧
        pivotalCount w 2 6 c = (if c = 3 then 2 else if c = 4 then 1 else 0) ∧
        pivotalCount w 3 6 c = pivotalCount w 2 6 c ∧
        pivotalCount w 4 6 c = pivotalCount w 2 6 c) ∧
    (let w : Fin 3 → ℕ := fun j => if j = 0 then 2 else 1
      ∀ c : ℕ,
        pivotalCount w 0 3 c = (if c = 2 then 2 else if c = 3 then 1 else 0) ∧
        pivotalCount w 1 3 c = (if c = 2 then 1 else 0) ∧
        pivotalCount w 2 3 c = pivotalCount w 1 3 c) ∧
    (let w : Fin 3 → ℕ := fun _ => 1
      ∀ (c : ℕ) (j : Fin 3), pivotalCount w j 2 c = (if c = 2 then 2 else 0)) := by
  refine ⟨fun n w i => ⟨fun q c S => by simp [pivotalBin], fun q hW hq => ?_⟩, table541,
    table211, table111⟩
  have hq0 : 0 < q := by omega
  -- `S ↦ S.erase i` is injective on the coalitions for which `i` is critical.
  have hinj : ∀ c, ∀ S₁ ∈ pivotalBin w i q c, ∀ S₂ ∈ pivotalBin w i q c,
      S₁.erase i = S₂.erase i → S₁ = S₂ := by
    intro c S₁ h₁ S₂ h₂ h
    have hi₁ : i ∈ S₁ := (Finset.mem_filter.mp h₁).2.2.1
    have hi₂ : i ∈ S₂ := (Finset.mem_filter.mp h₂).2.2.1
    rw [← Finset.insert_erase hi₁, ← Finset.insert_erase hi₂, h]
  -- Its image is the set of coalitions of the other players of size `c - 1` and weight in
  -- `[q - w i, q - 1]`.
  have himage : ∀ c : ℕ, 1 ≤ c →
      Finset.image (fun S => S.erase i) (pivotalBin w i q c) =
        ((Finset.univ.erase i).powerset).filter
          (fun T => T.card = c - 1 ∧ q - w i ≤ ∑ j ∈ T, w j ∧ ∑ j ∈ T, w j ≤ q - 1) := by
    intro c hc
    ext T
    rw [Finset.mem_image]
    constructor
    · rintro ⟨S, hS, rfl⟩
      exact erase_mem_of_mem_pivotalBin hq0 hS
    · intro hT
      refine ⟨insert i T, insert_mem_pivotalBin hq0 hc hT, Finset.erase_insert fun h => ?_⟩
      have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
      simpa using hsub h
  refine ⟨fun c hc _ => ?_, fun c hc _ => ⟨himage c hc, hinj c⟩⟩
  -- The count is the sum over the weights `x ∈ [q - w i, q - 1]` of the coalition counts.
  have hmap : ∀ T ∈ ((Finset.univ.erase i).powerset).filter
      (fun T => T.card = c - 1 ∧ q - w i ≤ ∑ j ∈ T, w j ∧ ∑ j ∈ T, w j ≤ q - 1),
      (∑ j ∈ T, w j) ∈ Finset.Ico (q - w i) q := by
    intro T hT
    have h := (Finset.mem_filter.mp hT).2
    rw [Finset.mem_Ico]
    omega
  rw [pivotalCount, ← Finset.card_image_of_injOn (f := fun S => S.erase i)
    (fun S₁ h₁ S₂ h₂ h => hinj c S₁ h₁ S₂ h₂ h), himage c hc,
    Finset.card_eq_sum_card_fiberwise hmap]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [((CoalitionCounts.coalitionCount_spec.1 n w i).1 x (c - 1)).1, Finset.filter_filter]
  rw [Finset.mem_Ico] at hx
  congr 1
  refine Finset.filter_congr fun T _ => ?_
  constructor
  · rintro ⟨⟨hcard, -, -⟩, hw⟩
    exact ⟨hcard, hw⟩
  · rintro ⟨hcard, hw⟩
    exact ⟨⟨hcard, by omega, by omega⟩, hw⟩

end PivotalCoalitions
