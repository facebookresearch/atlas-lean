/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.ZeckendorfBinaryExpansionZeckendorfRevBarZeckendorfRevEq

/-!
# Tests for reversing a barred Zeckendorf prefix

The examples cover a member, an equal maximal tail, and a strict tail that changes the prefix.
-/

namespace MathlibExtTest.ZeckendorfRevBarZeckendorfRevEq

open MetaMathlibExt

private def small (i : ℕ) : ℕ := if i = 0 then 1 else 0

private def equalTail (i : ℕ) : ℕ :=
  if i < 3 then small i else maxLStarBlock [1, 0] 3 i

private def greaterTail (i : ℕ) : ℕ := if i = 0 then 1 else if i = 3 then 2 else 0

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

private theorem small_prefix {x : ℕ → ℕ} (hx : ∀ i < 3, x i = small i) :
    IsLStarBlockSum [1, 0] {(0, 2)} (fun i => if i < 3 then x i else 0) := by
  convert small_sum using 1
  funext i
  by_cases hi : i < 3
  · simp [hi, hx i hi]
  · have hn : i ≠ 0 := by omega
    simp [hi, small, hn]

private theorem strictly_below_max {x : ℕ → ℕ} (hx : ∀ i < 3, x i = small i) :
    DescLexLT x (maxLStarBlock [1, 0] 0) := by
  refine ⟨2, ?_, fun i hi => ?_⟩
  · rw [hx 2 (by decide)]
    decide
  · rw [hx i (by omega)]
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl | rfl <;> decide

private theorem equal_prefix (i : ℕ) (hi : i < 3) : equalTail i = small i := by
  simp [equalTail, hi]

private theorem greater_prefix (i : ℕ) (hi : i < 3) : greaterTail i = small i := by
  have hn : i ≠ 3 := by omega
  simp [greaterTail, small, hn]

private theorem before_three (p : ℕ × ℕ) (hp : p ∈ ({(0, 2)} : Set (ℕ × ℕ))) : p.2 < 3 := by
  obtain rfl := Set.mem_singleton_iff.mp hp
  decide

private noncomputable abbrev reversedBar (x : ℕ → ℕ) (n : ℕ) : ℕ →₀ ℕ :=
  zeckendorfRev n (zeckendorfBar (periodicZeckendorfCollection [1, 0]) (zeckendorfRev n x))

example (hp : IsPeriodicZeckendorfPair [1, 0] [3, 1]) : reversedBar small 3 0 = 1 := by
  have h := (zeckendorfRev_bar_zeckendorfRev_eq hp small_larger_member
    (strictly_below_max (fun _ _ => rfl))).1 small_member 3 (by decide)
  simpa [small, reversedBar] using congrFun h 0

example (hp : IsPeriodicZeckendorfPair [1, 0] [3, 1]) :
    ∀ᶠ n in Filter.atTop, reversedBar equalTail n 3 = 1 := by
  classical
  have ht : maxLStarBlock [1, 0] 3 = (fun i => if i < 3 then 0 else equalTail i) := by
    funext i
    by_cases hi : i < 3
    · simp [hi, maxLStarBlock_of_lt hi]
    · simp [hi, equalTail]
  have hnot : ¬ DescLexLT (maxLStarBlock [1, 0] 3) (fun i => if i < 3 then 0 else equalTail i) := by
    rw [← ht]
    rintro ⟨k, hk, _⟩
    exact hk.false
  filter_upwards [(zeckendorfRev_bar_zeckendorfRev_eq hp equal_member
    (strictly_below_max equal_prefix)).2 3 {(0, 2)} (by decide) (small_prefix equal_prefix)
    before_three (Or.inl ht), Filter.eventually_ge_atTop 4] with n h hn
  rw [ite_eq_right hnot] at h
  rw [h]
  change (if 3 < n then equalTail 3 else 0) = 1
  rw [ite_eq_left (by omega : 3 < n)]
  decide

example (hp : IsPeriodicZeckendorfPair [1, 0] [3, 1]) :
    ∀ᶠ n in Filter.atTop,
      reversedBar greaterTail n 0 = 1 ∧ reversedBar greaterTail n 2 = 1 ∧
        reversedBar greaterTail n 3 = 0 := by
  classical
  have ht : DescLexLT (maxLStarBlock [1, 0] 3) (fun i => if i < 3 then 0 else greaterTail i) :=
    ⟨3, by decide, fun i hi => by simp [hi, maxLStarBlock_of_lt hi]⟩
  filter_upwards [(zeckendorfRev_bar_zeckendorfRev_eq hp greater_member
    (strictly_below_max greater_prefix)).2 3 {(0, 2)} (by decide) (small_prefix greater_prefix)
    before_three (Or.inr ht)] with n h
  rw [ite_eq_left ht] at h
  refine ⟨?_, ?_, ?_⟩
  · simpa [reversedBar, greaterTail, Pi.add_apply, Finsupp.single_apply] using congrFun h 0
  · simpa [reversedBar, greaterTail, Pi.add_apply] using congrFun h 2
  · simpa [reversedBar, Pi.add_apply, Finsupp.single_apply] using congrFun h 3

end MathlibExtTest.ZeckendorfRevBarZeckendorfRevEq
