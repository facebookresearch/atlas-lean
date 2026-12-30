/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Order.Monotone.Basic

/-!
# Turn signs around a disk

Carry each corner of a disk back through the product of its preceding labels. The resulting
points form a closed walk in a linear order. If every turn is strict, the walk must go both up
and down, so its cyclic turn signs change at least twice.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank

/-- Count changes in a linear sign list, starting with a prescribed preceding sign. -/
@[expose] public def changes : Bool → List Bool → ℕ
  | _, [] => 0
  | b, c :: cs => (if b = c then 0 else 1) + changes c cs

/-- Count changes of sign including the transition from the last sign to the first. -/
@[expose] public def cyclicChanges : List Bool → ℕ
  | [] => 0
  | b :: cs => changes b (cs ++ [b])

private theorem changes_mod (b z : Bool) (l : List Bool) :
    changes b (l ++ [z]) % 2 = if b = z then 0 else 1 := by
  induction l generalizing b with
  | nil => cases b <;> cases z <;> decide
  | cons c l ih =>
    cases b <;> cases c <;> cases z <;> simp [changes, Nat.add_mod, ih]

/-- Every cyclic sign list has an even number of changes. -/
public theorem even_cyclicChanges (l : List Bool) : Even (cyclicChanges l) := by
  cases l with
  | nil => exact ⟨0, rfl⟩
  | cons b l => simpa [Nat.even_iff, cyclicChanges] using changes_mod b b l

private theorem changes_eq_zero {b : Bool} {l : List Bool} : changes b l = 0 ↔ ∀ c ∈ l, c = b := by
  induction l generalizing b with
  | nil => simp [changes]
  | cons c l ih =>
    by_cases h : b = c
    · subst c
      simp [changes, ih]
    · simp [changes, h, Ne.symm h]

/-- A cyclic sign list containing both signs changes at least twice. -/
public theorem two_le_cyclicChanges {l : List Bool} (ht : true ∈ l) (hf : false ∈ l) :
    2 ≤ cyclicChanges l := by
  have hn : cyclicChanges l ≠ 0 := by
    cases l with
    | nil => simp at ht
    | cons b l =>
      intro h
      have hall := (changes_eq_zero (b := b) (l := l ++ [b])).mp h
      cases b <;> simp_all
  obtain ⟨k, hk⟩ := even_cyclicChanges l
  omega

private theorem changes_split (b c : Bool) (l r : List Bool) :
    changes b (l ++ c :: r) = changes b (l ++ [c]) + changes c r := by
  induction l generalizing b with
  | nil => simp [changes]
  | cons a l ih => simp [changes, ih, Nat.add_assoc]

private theorem cyclicChanges_join (b : Bool) (l r : List Bool) :
    cyclicChanges ((b :: l) ++ (b :: r)) = cyclicChanges (b :: l) + cyclicChanges (b :: r) := by
  simpa only [List.cons_append, cyclicChanges, List.append_assoc] using
    changes_split b b l (r ++ [b])

/-- A boundary winding through `d` periods has at least `2d` sign changes if one juncture in
every period has sign `b` and each period visits a juncture of the opposite sign. Splitting the
cyclic word at the repeated juncture accounts for the transition through the end of each period. -/
public theorem boundary_changes_ge_twice_degree (b : Bool) (rs : List (List Bool))
    (h : ∀ r ∈ rs, (!b) ∈ r) : 2 * rs.length ≤ cyclicChanges (rs.flatMap (b :: ·)) := by
  induction rs with
  | nil => simp [cyclicChanges]
  | cons r rs ih =>
    have hr : (!b) ∈ r := h _ List.mem_cons_self
    have h₁ : 2 ≤ cyclicChanges (b :: r) := by
      cases b <;> apply two_le_cyclicChanges <;> simp_all
    have h₂ := ih (fun s hs ↦ h s (List.mem_cons_of_mem _ hs))
    cases rs with
    | nil => simpa using h₁
    | cons s ss =>
      change 2 * ((s :: ss).length + 1) ≤
        cyclicChanges ((b :: r) ++ b :: (s ++ ss.flatMap (b :: ·)))
      rw [cyclicChanges_join]
      change 2 * (s :: ss).length ≤ cyclicChanges (b :: (s ++ ss.flatMap (b :: ·))) at h₂
      omega

private theorem closed_walk_has_rise {X : Type*} [LinearOrder X] (x : ℕ → X) {n : ℕ} (hn : 0 < n)
    (hclosed : x n = x 0) (hne : ∀ i < n, x i ≠ x (i + 1)) : ∃ i < n, x i < x (i + 1) := by
  by_contra! h
  have dec (i : ℕ) (hi : i < n) : x (i + 1) < x i := (h i hi).lt_of_ne (hne i hi).symm
  have walk (m : ℕ) (hm : m ≤ n) : x m ≤ x 0 := by
    induction m with
    | zero => rfl
    | succ m ih => exact (dec m hm).le.trans (ih (Nat.le_of_lt hm))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact (dec k (Nat.lt_succ_self k)).not_ge (hclosed ▸ walk k (Nat.le_succ k))

/-- A cyclic list of strict turns in a nonempty disk has at least two sign changes. The labels
are read in boundary order; `ρ g⁻¹` is the corresponding right action. -/
public theorem disk_two_turns {G X : Type*} [Group G] [LinearOrder X] (ρ : G →* X ≃o X)
    (g : ℕ → G) (p : ℕ → X) {n : ℕ} (hn : 0 < n) (hprod : ((List.range n).map g).prod = 1)
    (hclosed : p n = p 0) (hturn : ∀ i < n, ρ (g i)⁻¹ (p i) ≠ p (i + 1)) :
    2 ≤ cyclicChanges ((List.range n).map fun i ↦ decide (ρ (g i)⁻¹ (p i) < p (i + 1))) := by
  let d (i : ℕ) := ρ ((List.range i).map g).prod (p i)
  have heq : d n = d 0 := by simp [d, hprod, hclosed, RelIso.one_apply]
  have next (i : ℕ) : d (i + 1) = ρ ((List.range i).map g).prod (ρ (g i) (p (i + 1))) := by
    simp only [d, List.prod_range_succ, map_mul, RelIso.mul_apply]
  have hne (i : ℕ) (hi : i < n) : d i ≠ d (i + 1) := by
    rw [next]
    intro e
    have he := (ρ ((List.range i).map g).prod).injective e
    exact hturn i hi (by rw [he, map_inv, RelIso.inv_apply_self])
  have hlt (i : ℕ) : d i < d (i + 1) ↔ ρ (g i)⁻¹ (p i) < p (i + 1) := by
    rw [next, map_inv]
    exact (ρ ((List.range i).map g).prod).lt_iff_lt.trans (ρ (g i)).symm_apply_lt.symm
  obtain ⟨i, hi, hu⟩ := closed_walk_has_rise d hn heq hne
  obtain ⟨j, hj, hv⟩ := closed_walk_has_rise (X := Xᵒᵈ) d hn heq hne
  apply two_le_cyclicChanges
  · exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, decide_eq_true ((hlt i).mp hu)⟩
  · exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, decide_eq_false ((hlt j).not.mp hv.not_gt)⟩

end MathlibExt.GroupTheory.WiegoldNormalRank
