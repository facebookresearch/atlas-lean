/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SetFamily.Intersecting
public import Mathlib.Data.Finset.Slice
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Regular intersecting uniform families

If a nonempty intersecting family of `k`-sets on a finite ground set covers every point the same
number `r` of times, then the ground set has at most `k ^ 2` points.

Double counting gives `n * r = #𝓜 * k`; since every member meets a fixed member `A`, which has `k`
points each lying in `r` members, `#𝓜 ≤ k * r`. Hence `n * r ≤ k ^ 2 * r`, and `r > 0`.

## Main results

* `Set.Intersecting.card_le_sq_of_sized_of_regular`: the bound.
-/

@[expose] public section

open Finset

namespace Set.Intersecting

/-- A nonempty intersecting family `𝓜` of `k`-subsets of a finite type in which every point lies
in exactly `r` members has at most `k ^ 2` points in its ground set. -/
theorem card_le_sq_of_sized_of_regular {α : Type*} [Fintype α] [DecidableEq α]
    {𝓜 : Finset (Finset α)} {k r : ℕ} (hintersect : (𝓜 : Set (Finset α)).Intersecting)
    (hne : 𝓜.Nonempty) (huniform : (𝓜 : Set (Finset α)).Sized k)
    (hregular : ∀ i : α, #{S ∈ 𝓜 | i ∈ S} = r) :
    Fintype.card α ≤ k ^ 2 := by
  have huniform : ∀ S ∈ 𝓜, S.card = k := fun S hS => huniform hS
  have hintersect : ∀ S ∈ 𝓜, ∀ T ∈ 𝓜, (S ∩ T).Nonempty := fun S hS T hT => by
    rw [Finset.nonempty_iff_ne_empty, Ne, ← Finset.disjoint_iff_inter_eq_empty]
    exact hintersect hS hT
  have hregular : ∀ i : α, (∑ S ∈ 𝓜, if i ∈ S then 1 else 0) = r := fun i => by
    rw [Finset.sum_boole, Nat.cast_id, hregular i]
  obtain ⟨A, hA⟩ := hne
  have hAne : A.Nonempty := by
    simpa using hintersect A hA A hA
  have hk : k > 0 := by
    rw [← huniform A hA]
    exact Finset.card_pos.mpr hAne
  have hdouble : Fintype.card α * r = 𝓜.card * k := by
    calc
      Fintype.card α * r = ∑ i : α, r := by simp
      _ = ∑ i : α, ∑ S ∈ 𝓜, if i ∈ S then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (hregular i).symm
      _ = ∑ S ∈ 𝓜, ∑ i : α, if i ∈ S then 1 else 0 := by
        rw [Finset.sum_comm]
      _ = ∑ S ∈ 𝓜, S.card := by
        apply Finset.sum_congr rfl
        intro S hS
        simp
      _ = ∑ S ∈ 𝓜, k := by
        apply Finset.sum_congr rfl
        intro S hS
        exact huniform S hS
      _ = 𝓜.card * k := by simp
  have hcover : 𝓜.card ≤ k * r := by
    calc
      𝓜.card = ∑ T ∈ 𝓜, 1 := by simp
      _ ≤ ∑ T ∈ 𝓜, ∑ i ∈ A, if i ∈ T then 1 else 0 := by
        apply Finset.sum_le_sum
        intro T hT
        obtain ⟨i, hi⟩ := hintersect A hA T hT
        have hiA : i ∈ A := (Finset.mem_inter.mp hi).1
        have hiT : i ∈ T := (Finset.mem_inter.mp hi).2
        calc
          1 = (if i ∈ T then 1 else 0) := by simp [hiT]
          _ ≤ ∑ j ∈ A, if j ∈ T then 1 else 0 := by
            exact Finset.single_le_sum
              (s := A) (f := fun j => if j ∈ T then (1 : ℕ) else 0)
              (fun j hj => Nat.zero_le _) hiA
      _ = ∑ i ∈ A, ∑ T ∈ 𝓜, if i ∈ T then 1 else 0 := by
        rw [Finset.sum_comm]
      _ = ∑ i ∈ A, r := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hregular i
      _ = k * r := by
        simp [huniform A hA]
  have hm : 𝓜.card > 0 := Finset.card_pos.mpr ⟨A, hA⟩
  have hr : r > 0 := by
    by_contra hnot
    have hr0 : r = 0 := Nat.eq_zero_of_not_pos hnot
    have hzero : 𝓜.card * k = 0 := by
      calc
        𝓜.card * k = Fintype.card α * r := hdouble.symm
        _ = 0 := by simp [hr0]
    exact (Nat.ne_of_gt (Nat.mul_pos hm hk)) hzero
  have hmul : Fintype.card α * r ≤ k ^ 2 * r := by
    calc
      Fintype.card α * r = 𝓜.card * k := hdouble
      _ ≤ (k * r) * k := Nat.mul_le_mul_right k hcover
      _ = k ^ 2 * r := by ring
  by_contra hle
  have hlt : Fintype.card α > k ^ 2 := Nat.lt_of_not_ge hle
  have hltmul : Fintype.card α * r > k ^ 2 * r :=
    mul_lt_mul_of_pos_right hlt hr
  exact (not_lt_of_ge hmul) hltmul

end Set.Intersecting
