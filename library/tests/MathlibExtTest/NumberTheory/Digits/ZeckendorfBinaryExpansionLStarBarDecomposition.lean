/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.ZeckendorfBinaryExpansionLStarBarDecomposition

/-!
# Tests for decomposition along L-star blocks

The tests apply `MetaMathlibExt.lStarBar_decomposition` to the lists `[1, 0]` and `[3, 1]`,
assuming that they form a periodic Zeckendorf pair. They check membership and the absence of
cuts, and identify the unique cut at index three for both an infinite maximal tail and a
strictly greater tail. Both nonmembers have a nonzero proper block before their cut.

## Main results

The examples verify `MetaMathlibExt.lStarBar_decomposition` on these coefficient functions.

## References

* Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
  Corollary 1 (`integers-2025-A25-cor-1`).
-/

namespace MathlibExtTest.NumberTheory.Digits.ZeckendorfBinaryExpansionLStarBarDecomposition

open MetaMathlibExt

private def small (i : ℕ) : ℕ := if i = 0 then 1 else 0

private def equalTail (i : ℕ) : ℕ :=
  if i < 3 then small i else maxLStarBlock [1, 0] 3 i

private def greaterTail (i : ℕ) : ℕ := if i = 0 then 1 else if i = 3 then 2 else 0

private def HasCut (x : ℕ → ℕ) (b : ℕ) : Prop :=
  ∃ I, IsLStarBlockSum [1, 0] I (fun i => if i < b then x i else 0) ∧
    (∀ p ∈ I, p.2 < b) ∧ (maxLStarBlock [1, 0] b = (fun i => if i < b then 0 else x i) ∨
      DescLexLT (maxLStarBlock [1, 0] b) (fun i => if i < b then 0 else x i))

private theorem bounded_member {x : ℕ → ℕ} (hx : x ≠ 0) (hd : ∀ i, x i < 3) :
    x ∈ lStarCollection [3, 1] := by
  refine ⟨hx, {p | p.1 = p.2}, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact hp.le
  · intro p hp q hq hne
    apply Set.disjoint_left.mpr
    intro i hip hiq
    apply hne
    have h₁ := hip.1
    have h₂ := hip.2
    have h₃ := hiq.1
    have h₄ := hiq.2
    change p.1 = p.2 at hp
    change q.1 = q.2 at hq
    apply Prod.ext <;> omega
  · intro p hp
    refine ⟨fun i hpi hip => ?_, ?_⟩
    · dsimp at hp hpi hip
      omega
    · rw [← hp, maxLStarBlock_of_le le_rfl]
      simpa using hd p.1
  · intro i hi
    exact (hi (i, i) rfl ⟨le_rfl, le_rfl⟩).elim

private theorem small_sum : IsLStarBlockSum [1, 0] {(0, 2)} small := by
  apply isLStarBlockSum_iff.mpr
  refine ⟨by simp, ?_, ?_⟩
  · intro p hp
    obtain rfl := Set.mem_singleton_iff.mp hp
    refine ⟨by decide, ?_, by decide⟩
    intro i hi
    have h : i = 0 ∨ i = 1 := by obtain ⟨h₁, h₂⟩ := hi; omega
    rcases h with rfl | rfl <;> decide
  · intro i hi
    have h : i = 0 := by by_contra hn; exact hi (ite_eq_right hn)
    subst i
    exact Set.mem_iUnion₂.mpr ⟨(0, 2), rfl, by decide⟩

private theorem small_member : small ∈ lStarCollection [1, 0] :=
  ⟨fun h => by simpa [small] using congrFun h 0, {(0, 2)}, small_sum⟩

private theorem small_larger_member : small ∈ lStarCollection [3, 1] :=
  bounded_member (fun h => by simpa [small] using congrFun h 0)
    (fun i => by unfold small; split_ifs <;> decide)

private theorem equal_member : equalTail ∈ lStarCollection [3, 1] := by
  apply bounded_member (fun h => by simpa [equalTail, small] using congrFun h 0)
  intro i
  unfold equalTail
  split_ifs with hi
  · unfold small
    split_ifs <;> decide
  · rw [maxLStarBlock_of_le (le_of_not_gt hi)]
    have hm : (i - 3) % 2 < 2 := Nat.mod_lt _ (by decide)
    have he : (i - 3) % 2 = 0 ∨ (i - 3) % 2 = 1 := by omega
    rcases he with he | he <;> simp [he]

private theorem greater_member : greaterTail ∈ lStarCollection [3, 1] :=
  bounded_member (fun h => by simpa [greaterTail] using congrFun h 0)
    (fun i => by unfold greaterTail; split_ifs <;> decide)

private theorem cut_equal : HasCut equalTail 3 := by
  have hp : (fun i => if i < 3 then equalTail i else 0) = small := by
    funext i
    by_cases hi : i < 3
    · simp [equalTail, hi]
    · have hn : i ≠ 0 := by omega
      simp [hi, small, hn]
  have ht : maxLStarBlock [1, 0] 3 = (fun i => if i < 3 then 0 else equalTail i) := by
    funext i
    by_cases hi : i < 3
    · simp [hi, maxLStarBlock_of_lt hi]
    · simp [hi, equalTail]
  refine ⟨{(0, 2)}, ?_, ?_, Or.inl ht⟩
  · rw [hp]
    exact small_sum
  · intro p hp
    obtain rfl := Set.mem_singleton_iff.mp hp
    decide

private theorem cut_greater : HasCut greaterTail 3 := by
  have hp : (fun i => if i < 3 then greaterTail i else 0) = small := by
    funext i
    by_cases hi : i < 3
    · have hn : i ≠ 3 := by omega
      simp [greaterTail, small, hi, hn]
    · have hn : i ≠ 0 := by omega
      simp [hi, small, hn]
  refine ⟨{(0, 2)}, ?_, ?_, Or.inr ⟨3, by decide, ?_⟩⟩
  · rw [hp]
    exact small_sum
  · intro p hp
    obtain rfl := Set.mem_singleton_iff.mp hp
    decide
  · intro i hi
    simp [hi, maxLStarBlock_of_lt hi]

example (hp : IsPeriodicZeckendorfPair [1, 0] [3, 1]) : ¬ ∃ b, HasCut small b :=
  (lStarBar_decomposition hp small_larger_member).1.mp small_member

private theorem unique_three (hp : IsPeriodicZeckendorfPair [1, 0] [3, 1])
    {x : ℕ → ℕ} (hx : x ∈ lStarCollection [3, 1]) (hc : HasCut x 3) :
    x ∉ lStarCollection [1, 0] ∧ ∀ b, HasCut x b ↔ b = 3 := by
  have hn : x ∉ lStarCollection [1, 0] := fun h =>
    (lStarBar_decomposition hp hx).1.mp h ⟨3, hc⟩
  obtain ⟨b, hb, hu⟩ := (lStarBar_decomposition hp hx).2 hn
  have hb3 : b = 3 := (hu 3 hc).symm
  refine ⟨hn, fun c => ⟨fun h => (hu c h).trans hb3, ?_⟩⟩
  rintro rfl
  exact hc

example (hp : IsPeriodicZeckendorfPair [1, 0] [3, 1]) :
    equalTail ∉ lStarCollection [1, 0] ∧ ∀ b, HasCut equalTail b ↔ b = 3 :=
  unique_three hp equal_member cut_equal

example (hp : IsPeriodicZeckendorfPair [1, 0] [3, 1]) :
    greaterTail ∉ lStarCollection [1, 0] ∧ ∀ b, HasCut greaterTail b ↔ b = 3 :=
  unique_three hp greater_member cut_greater

end MathlibExtTest.NumberTheory.Digits.ZeckendorfBinaryExpansionLStarBarDecomposition
