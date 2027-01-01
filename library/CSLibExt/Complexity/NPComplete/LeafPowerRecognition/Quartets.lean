/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.LeafPowerRecognition.Away
import Mathlib.Data.Finset.Card

/-! # From order constraints to pairs of disjoint paths -/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.LeafPowerRecognition.Reduction

/-- A quartet `a b | c d`, with one pair on each side of the split. -/
abbrev Quartet := ℕ × ℕ × ℕ × ℕ

/-- Species at the left of symbol `i`. Species zero and one mark the ends of the spine. -/
def left (i : ℕ) := 2 + 2 * i

/-- Species at the right of symbol `i`. -/
def right (i : ℕ) := left i + 1

/-- Number of species for `s` symbols. -/
def species (s : ℕ) := 2 + 2 * s

/-- The first family orients the intervals, the second separates them, and the last
keeps each excluded symbol off its two endpoints' path. -/
def quartets (s : ℕ) (cs : List Triple) : List Quartet :=
  (List.range s).map (fun i => (0, left i, right i, 1)) ++
  ((List.range s).flatMap fun i => (List.range s).flatMap fun j =>
    if i < j then [(left i, right i, left j, right j)] else []) ++
  cs.map (fun t => (left t.2.1, left t.2.2, left t.1, right t.1))

/-- All four entries are in range and each entry of one pair differs from both entries
of the other pair. -/
def Valid (a : ℕ) (q : Quartet) : Prop :=
  q.1 < a ∧ q.2.1 < a ∧ q.2.2.1 < a ∧ q.2.2.2 < a ∧
  q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧ q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2

/-- The two pairs are strictly separated by a cut at `k`. -/
def SplitAt (p : ℕ → ℕ) (k : ℕ) (q : Quartet) : Prop :=
  (p q.1 < k ∧ p q.2.1 < k ∧ k < p q.2.2.1 ∧ k < p q.2.2.2) ∨
  (k < p q.1 ∧ k < p q.2.1 ∧ p q.2.2.1 < k ∧ p q.2.2.2 < k)

/-- There exist `D > 0` and natural positions `p i ≤ D` for all `i`, with `p 0 = 0` and
`p 1 = D`. For each quartet in `qs` some integer cut strictly separates its two pairs. -/
def Layout (qs : List Quartet) : Prop :=
  ∃ (D : ℕ) (p : ℕ → ℕ), 0 < D ∧ p 0 = 0 ∧ p 1 = D ∧ (∀ i, p i ≤ D) ∧
    ∀ q ∈ qs, ∃ k, SplitAt p k q

/-- The generated quartets are valid for any positive variable count. -/
theorem quartets_valid {n m : ℕ} (hn : 0 < n) (bits : List Bool) :
    ∀ q ∈ quartets (symbols n m) (constraints n m bits), Valid (species (symbols n m)) q := by
  simp only [quartets, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  rintro q ((⟨i, hi, rfl⟩ | ⟨i, hi, j, hj, h⟩) | ⟨t, ht, rfl⟩)
  · dsimp [Valid, species, right, left]; omega
  · split at h
    · obtain rfl := List.mem_singleton.mp h
      dsimp [Valid, species, right, left]
      omega
    · simp at h
  · have := constraints_valid hn bits ht
    dsimp [Valid, species, right, left]
    omega

/-- If all three indices of each constraint are below `s`, any realizing order on the first
`s` symbols gives an integer layout of their quartets. -/
theorem layout_of_ordered {s : ℕ} {cs : List Triple} (h : Ordered s cs)
    (hb : ∀ t ∈ cs, t.1 < s ∧ t.2.1 < s ∧ t.2.2 < s) : Layout (quartets s cs) := by
  obtain ⟨p, hinj, ho⟩ := h
  let M := (Finset.range s).sup p
  have hM (i : ℕ) (hi : i < s) : p i ≤ M := Finset.le_sup (f := p) (Finset.mem_range.mpr hi)
  let D := 4 * M + 6
  let f := fun u : ℕ => if u = 0 then 0 else if u = 1 then D else
    4 * min (p ((u - 2) / 2)) M + 2 + 2 * (u % 2)
  have lo (i : ℕ) (hi : i < s) : f (left i) = 4 * p i + 2 := by
    have he : (left i - 2) / 2 = i := by unfold left; omega
    have hm : left i % 2 = 0 := by unfold left; omega
    have hn : left i ≥ 2 := by unfold left; omega
    simp [f, he, hm, min_eq_left (hM i hi), show left i ≠ 0 by omega, show left i ≠ 1 by omega]
  have up (i : ℕ) (hi : i < s) : f (right i) = 4 * p i + 4 := by
    have he : (right i - 2) / 2 = i := by unfold right left; omega
    have hm : right i % 2 = 1 := by unfold right left; omega
    have hn : right i ≥ 2 := by unfold right left; omega
    simp [f, he, hm, min_eq_left (hM i hi), show right i ≠ 0 by omega, show right i ≠ 1 by omega]
  have h₀ : f 0 = 0 := rfl
  have h₁ : f 1 = D := rfl
  refine ⟨D, f, by unfold D; omega, h₀, h₁, ?_, ?_⟩
  · intro i
    dsimp only [f, D]
    split_ifs <;> omega
  simp only [quartets, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  rintro q ((⟨i, hi, rfl⟩ | ⟨i, hi, j, hj, he⟩) | ⟨t, ht, rfl⟩)
  · refine ⟨4 * p i + 3, Or.inl ?_⟩
    dsimp only
    rw [lo i hi, up i hi, h₀, h₁]
    have := hM i hi
    unfold D
    omega
  · split at he
    · rename_i hij
      obtain rfl := List.mem_singleton.mp he
      have hne := hinj i hi j hj hij.ne
      refine ⟨4 * min (p i) (p j) + 5, ?_⟩
      simp only [SplitAt, lo i hi, lo j hj, up i hi, up j hj]
      omega
    · simp at he
  · obtain ⟨hi, ha, hb'⟩ := hb t ht
    rcases ho t ht with h | h
    · refine ⟨4 * p t.1 + 5, .inr ?_⟩
      simp only [lo _ ha, lo _ hb', lo _ hi, up _ hi]
      omega
    · refine ⟨4 * p t.1 + 1, .inl ?_⟩
      simp only [lo _ ha, lo _ hb', lo _ hi, up _ hi]
      omega

end MetaMathlibExt.Complexity.NPComplete.LeafPowerRecognition.Reduction
