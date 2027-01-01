/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Rotate
public import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.Max

@[expose] public section

namespace MetaMathlibExt

/-- **Raney's cycle lemma for arbitrary integer lists.** Let $a = (a_0, \dots, a_{n-1})$ be a
list of integers whose entries sum to $-1$. Then there is exactly one index $r$ with $0 \le r < n$
such that every proper prefix of the rotation $(a_r, \dots, a_{n-1}, a_0, \dots, a_{r-1})$ has
nonnegative sum: for every $t$ with $0 \le t < n$, the sum of the first $t$ entries of this
rotation is at least $0$. -/
theorem raney_cycle_lemma_sum_neg_one_general
    (a : List Int) (hsum : a.sum = -1) :
    ∃! r : Fin a.length, ∀ t : Nat, t < a.length → 0 ≤ ((a.rotate r.val).take t).sum := by
  -- In the doubled list every rotation is a single interval, even across the cut.
  let P (k : Nat) := ((a ++ a).take k).sum
  have shift (k : Nat) (hk : k ≤ a.length) : P (a.length + k) = P k - 1 := by
    unfold P
    rw [List.take_length_add_append, List.sum_append, hsum, List.take_append_of_le_length hk]
    omega
  let Good (r : Nat) := ∀ t < a.length, P r ≤ P (r + t)
  have good_iff (r : Nat) (hr : r ≤ a.length) :
      (∀ t < a.length, 0 ≤ ((a.rotate r).take t).sum) ↔ Good r := by
    have rot : ((a ++ a).drop r).take a.length = a.rotate r := by
      rw [List.take_drop, Nat.add_comm, List.take_length_add_append,
        List.drop_append_of_le_length hr, List.rotate_eq_drop_append_take hr]
    refine forall_congr' fun t => forall_congr' fun ht => ?_
    unfold P
    rw [List.take_add, List.sum_append, ← rot, List.take_take, min_eq_left ht.le]
    omega
  -- Pick the first minimum, so every prefix before it is higher by at least one.
  have hne : (Finset.range a.length).Nonempty := by
    refine ⟨0, Finset.mem_range.mpr (List.length_pos_iff.mpr ?_)⟩
    rintro rfl
    simp at hsum
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image _ P hne
  have hex : ∃ k, P k = P i := ⟨i, rfl⟩
  let r := Nat.find hex
  have hr : r < a.length := lt_of_le_of_lt (Nat.find_min' hex rfl) (Finset.mem_range.mp hi)
  have hPr : P r = P i := Nat.find_spec hex
  have good : Good r := by
    intro t ht
    by_cases h : r + t < a.length
    · exact hPr.le.trans (hmin _ (Finset.mem_range.mpr h))
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    have hkr : k < r := by omega
    have hkn := hkr.trans hr
    rw [hk, shift k hkn.le, hPr, Int.le_sub_one_iff]
    exact lt_of_le_of_ne (hmin k (Finset.mem_range.mpr hkn)) (Ne.symm (Nat.find_min hex hkr))
  -- Two good cuts j < i would give P j ≤ P i ≤ P (a.length + j) = P j - 1.
  have le_of_good {i j : Nat} (hi : i < a.length) (hj : j < a.length)
      (gi : Good i) (gj : Good j) : i ≤ j := by
    by_contra h
    have h₁ := gj (i - j) (by omega)
    have h₂ := gi (a.length + j - i) (by omega)
    rw [Nat.add_sub_of_le (by omega)] at h₁
    rw [Nat.add_sub_of_le (by omega), shift j hj.le, Int.le_sub_one_iff] at h₂
    exact h₂.not_ge h₁
  refine ⟨⟨r, hr⟩, (good_iff r hr.le).mpr good, ?_⟩
  intro s hs
  have gs := (good_iff s.val s.isLt.le).mp hs
  exact Fin.ext (le_antisymm (le_of_good s.isLt hr gs good) (le_of_good hr s.isLt good gs))

set_option linter.unusedVariables false in
/-- **Raney's cycle lemma.** Let $a = (a_0, \dots, a_{n-1})$ be a list of integers, each at least
$-1$, whose entries sum to $-1$. Then there is exactly one index $r$ with $0 \le r < n$ such that
every proper prefix of the rotation $(a_r, \dots, a_{n-1}, a_0, \dots, a_{r-1})$ has nonnegative
sum: for every $t$ with $0 \le t < n$, the sum of the first $t$ entries of this rotation is at
least $0$.

The hypothesis that every entry is at least $-1$ is not needed; Raney's cycle lemma for arbitrary
integer lists proves the same conclusion without it.

Proves `Wanted` entry `raney_cycle_lemma_sum_neg_one`.

Source: `https://cs.uwaterloo.ca/journals/JIS/VOL24/Haupt/haupt4.tex`, lines 804-807 (frozen).
Lean's zero-based left rotation is a bijective reindexing of the source's cut after `a_r`;
`t < a.length` ranges over every proper prefix, with `t = 0` giving the true empty-prefix
condition. The lower bound `hlower` is not needed; see `raney_cycle_lemma_sum_neg_one_general`.
Grounded record: `jis_grounded_7df8f01cf825a78240bfc1d3`.
Concept: `jis_dep_4e5e1a90d8c5f1fdb136c3c0`.
Source file SHA-256: `1b412146e9dba7d9302d274268baf3e35239b8369473faf57f086f918e3b66af`.
Exact span SHA-256: `c5a3ab122e3bf8a75f6f8c7999cd1e20f508115ff91a537497e61ab7c1359b23`.
Corrected counts: 3 mentions / 1 paper / 1 proof use.
-/
@[nolint unusedArguments]
theorem raney_cycle_lemma_sum_neg_one
    (a : List Int) (hlower : ∀ x ∈ a, -1 ≤ x) (hsum : a.sum = -1) :
    ∃! r : Fin a.length, ∀ t : Nat, t < a.length → 0 ≤ ((a.rotate r.val).take t).sum := by
  exact raney_cycle_lemma_sum_neg_one_general a hsum

end MetaMathlibExt
