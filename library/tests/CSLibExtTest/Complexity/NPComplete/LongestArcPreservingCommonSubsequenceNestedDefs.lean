/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.LongestArcPreservingCommonSubsequenceNestedDefs

namespace MetaMathlibExt.Complexity.NPComplete.LongestArcPreservingCommonSubsequenceNested

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : LongestArcPreservingCommonSubsequenceNestedInstance) :
    longestArcPreservingCommonSubsequenceNestedDec (bitEncode i) = true ↔
      WellFormed i ∧ LongestArcPreservingCommonSubsequenceNestedFeasible i := by
  simp [longestArcPreservingCommonSubsequenceNestedDec, bitDecode_bitEncode]

/-- The instance type. -/
private abbrev Inst : Type := LongestArcPreservingCommonSubsequenceNestedInstance

/-- Two equal one-letter sequences have the common subsequence of length `1`. -/
private theorem single_feasible (k : ℕ) (hk : k ≤ 1) :
    LongestArcPreservingCommonSubsequenceNestedFeasible (([5], [], [5], [], k) : Inst) :=
  ⟨1, hk, (OrderIso.refl _).toOrderEmbedding, (OrderIso.refl _).toOrderEmbedding, fun _ => rfl,
    fun _ _ => by simp⟩

/-- `5` and `5` share a common subsequence of length `1`: accepted. -/
example : longestArcPreservingCommonSubsequenceNestedDec
    (bitEncode (([5], [], [5], [], 1) : Inst)) = true :=
  (dec_bitEncode _).2 ⟨⟨by unfold IsNestedArcSet; decide,
    by unfold IsNestedArcSet; decide, by decide⟩, single_feasible 1 le_rfl⟩

/-- `5` and `6` share no letter, so no common subsequence of length `1` exists. -/
private theorem distinct_infeasible :
    ¬ LongestArcPreservingCommonSubsequenceNestedFeasible (([5], [], [6], [], 1) : Inst) := by
  rintro ⟨ℓ, hℓ, f, g, hl, -⟩
  change 1 ≤ ℓ at hℓ
  have h := hl ⟨0, by omega⟩
  generalize f ⟨0, _⟩ = a at h
  generalize g ⟨0, _⟩ = b at h
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  change a < 1 at ha
  change b < 1 at hb
  obtain rfl : a = 0 := by omega
  obtain rfl : b = 0 := by omega
  simp at h

/-- The decision problem rejects the well-formed instance `5` against `6`. -/
example : WellFormed (([5], [], [6], [], 1) : Inst) ∧
    longestArcPreservingCommonSubsequenceNestedDec
      (bitEncode (([5], [], [6], [], 1) : Inst)) = false := by
  refine ⟨⟨by unfold IsNestedArcSet; decide, by unfold IsNestedArcSet; decide, by decide⟩, ?_⟩
  cases h : longestArcPreservingCommonSubsequenceNestedDec
    (bitEncode (([5], [], [6], [], 1) : Inst))
  · rfl
  · exact absurd ((dec_bitEncode _).1 h).2 distinct_infeasible

/-- Arcs must be preserved: `1 1` with the arc `(0, 1)` against `1 1` without arcs has no common
subsequence of length `2`, since both embeddings of `Fin 2` are the identity. -/
example : WellFormed (([1, 1], [(0, 1)], [1, 1], [], 2) : Inst) ∧
    ¬ LongestArcPreservingCommonSubsequenceNestedFeasible
      (([1, 1], [(0, 1)], [1, 1], [], 2) : Inst) := by
  refine ⟨⟨by unfold IsNestedArcSet; decide, by unfold IsNestedArcSet; decide, by decide⟩, ?_⟩
  rintro ⟨ℓ, hℓ, f, g, -, harc⟩
  change 2 ≤ ℓ at hℓ
  have hlt := f.strictMono (show (⟨0, by omega⟩ : Fin ℓ) < ⟨1, by omega⟩ from by simp)
  have h := (harc ⟨0, by omega⟩ ⟨1, by omega⟩).1
  generalize f ⟨0, _⟩ = a at h hlt
  generalize f ⟨1, _⟩ = b at h hlt
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  change a < 2 at ha
  change b < 2 at hb
  simp only [Fin.mk_lt_mk] at hlt
  obtain rfl : a = 0 := by omega
  obtain rfl : b = 1 := by omega
  simpa using h (by simp)

/-- The bound must be positive, although `k = 0` is met by any common subsequence. -/
example : LongestArcPreservingCommonSubsequenceNestedFeasible (([5], [], [5], [], 0) : Inst) ∧
    ¬ WellFormed (([5], [], [5], [], 0) : Inst) :=
  ⟨single_feasible 0 (Nat.zero_le _), fun h => absurd h.2.2 (by decide)⟩

/-- An arc `(1, 0)` with its endpoints in the wrong order is malformed, although the length-`1`
subsequence never meets it. -/
example : LongestArcPreservingCommonSubsequenceNestedFeasible (([1, 1], [(1, 0)], [1, 1], [], 1) :
      Inst) ∧
    ¬ WellFormed (([1, 1], [(1, 0)], [1, 1], [], 1) : Inst) := by
  refine ⟨⟨1, le_rfl, Fin.castLEOrderEmb (by decide), Fin.castLEOrderEmb (by decide),
    fun _ => rfl, fun t t' => ?_⟩, fun h => absurd h.1 (by unfold IsNestedArcSet; decide)⟩
  obtain ⟨t, ht⟩ := t
  obtain ⟨t', ht'⟩ := t'
  obtain rfl : t = 0 := by omega
  obtain rfl : t' = 0 := by omega
  simp

/-- Crossing arcs `(0, 2)` and `(1, 3)` are not a nested arc set. -/
example : ¬ IsNestedArcSet 4 [(0, 2), (1, 3)] := by unfold IsNestedArcSet; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : longestArcPreservingCommonSubsequenceNestedDec [true] = false := by
  have h : bitDecode (α := LongestArcPreservingCommonSubsequenceNestedInstance) [true] = none := rfl
  simp [longestArcPreservingCommonSubsequenceNestedDec, h]

end MetaMathlibExt.Complexity.NPComplete.LongestArcPreservingCommonSubsequenceNested
