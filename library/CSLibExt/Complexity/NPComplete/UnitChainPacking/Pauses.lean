/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitChainPacking.Midpoints

/-!
# Work completed at a guard pause

For a finite family of contiguous items, suppose the number of active items
rises from slot `d` to slot `d+1`. Let `t > d+1` be a slot with at most one
active item. If every length exceeds `t-(d+1)`, the work processed before `t`
equals the total length of the finished items plus `t-(d+1)`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitChainPacking

open Finset

variable {α : Type*} [Fintype α]

/-- Items running in slot `t` for starts `s` and lengths `a`. -/
def active (a s : α → ℕ) (t : ℕ) :=
  univ.filter fun j => s j ≤ t ∧ t < s j + a j

/-- Items finished before slot `t` for starts `s` and lengths `a`. -/
def finished (a s : α → ℕ) (t : ℕ) :=
  univ.filter fun j => s j + a j ≤ t

/-- Units processed strictly before `t` by contiguous items with lengths `a` and starts `s`. -/
def processed (a s : α → ℕ) (t : ℕ) := ∑ j, min (a j) (t - s j)

/-- Suppose the number of active items rises after slot `d` and at most one item
is active at `t > d+1`. If each length exceeds the number of intervening slots,
exactly that many processed units at `t` belong to unfinished items. -/
theorem pause_exit {a s : α → ℕ} {d t : ℕ} (ht : d + 1 < t)
    (hl : ∀ j, t - (d + 1) < a j)
    (he : (active a s d).card < (active a s (d + 1)).card)
    (hx : (active a s t).card ≤ 1) :
    processed a s t = (∑ j ∈ finished a s t, a j) + (t - (d + 1)) := by
  classical
  obtain ⟨i, hi, ho⟩ := exists_mem_notMem_of_card_lt_card he
  simp only [active, mem_filter, mem_univ, true_and] at hi ho
  have hs : s i = d + 1 := by omega
  have hi' : i ∈ active a s t := by
    have := hl i
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩
  unfold processed finished
  rw [sum_filter, ← sum_ite_eq_of_mem univ i (fun _ => t - (d + 1)) (mem_univ i),
    ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases hij : i = j
  · subst j
    have := hl i
    simp only [↓reduceIte]
    split_ifs <;> omega
  have ho' : j ∉ active a s t := fun h => hij (card_le_one.mp hx _ hi' _ h)
  simp only [active, mem_filter, mem_univ, true_and] at ho'
  split_ifs <;> omega

/-- Given a guard count `r > 0` through cut `i < P` and displacements `u < v` in `[0,P]`,
suppose `r + 2*i + 1 = (i+1)*B`. If the processed units before the exit are
`r + 2*v`, the item count rises after slot `r+u-1`, and at most one item runs
on exit, lengths greater than `P` and divisible by the same `M > 2*P` as `B`
force the midpoint equation and an exact completed subtotal. -/
theorem pause_midpoint {a s : α → ℕ} {P M B r i u v : ℕ}
    (hr : 0 < r) (hi : i < P) (hu : u < v) (hv : v ≤ P)
    (hb : r + 2 * i + 1 = (i + 1) * B) (hm : 2 * P < M) (hd : M ∣ B)
    (hl : ∀ j, P < a j) (ha : ∀ j, M ∣ a j)
    (he : (active a s (r + u - 1)).card < (active a s (r + u)).card)
    (hx : (active a s (r + v)).card ≤ 1)
    (hw : processed a s (r + v) = r + 2 * v) :
    u + v = 2 * i + 1 ∧ (∑ j ∈ finished a s (r + v), a j) = (i + 1) * B := by
  have h1 : r + u - 1 + 1 = r + u := by omega
  have hp := pause_exit (d := r + u - 1) (t := r + v) (by omega)
    (fun j => show r + v - (r + u - 1 + 1) < a j from by have := hl j; omega)
    (by rw [h1]; exact he) hx
  let z := ∑ j ∈ finished a s (r + v), a j
  have hz : z = r + (u + v) := by unfold z; omega
  obtain ⟨l, h₁⟩ : M ∣ z := dvd_sum (fun j _ => ha j)
  obtain ⟨k, h₂⟩ : M ∣ (i + 1) * B := dvd_mul_of_dvd_right hd _
  have h : M * l + (2 * i + 1) = M * k + (u + v) := by omega
  have hmod := congrArg (· % M) h
  rw [Nat.mul_add_mod_self_left, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at hmod
  exact ⟨hmod.symm, by change z = _; omega⟩

end MetaMathlibExt.Complexity.NPComplete.UnitChainPacking
