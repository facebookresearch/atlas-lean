/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.SemigroupIdentities.Internal.KnownTables
public import Mathlib.Data.List.Permutation

/-!
# The Brandt monoid of order six

The Brandt monoid of order six consists of the `2 × 2` matrix units, zero and a unit. This file
compares the letters of words with equal values in this monoid, and words with few letters.
-/

@[expose] public section

namespace MathlibExt.Algebra.SemigroupIdentities.Internal

/-! ### The monoid -/

-- The table of the Brandt monoid: `0` is the zero, `1` and `2` are the matrix units `a` and `b` off
-- the diagonal, `3` is `a b`, `4` is `b a`, and `5` is the unit.
def monoidTable : ℕ := tableCode
  [[0, 0, 0, 0, 0, 0], [0, 0, 3, 0, 1, 1], [0, 4, 0, 2, 0, 2], [0, 1, 0, 3, 0, 3],
    [0, 0, 2, 0, 4, 4], [0, 1, 2, 3, 4, 5]]

-- The multiplication of the Brandt monoid is associative.
instance instAssociativeMonoidTable : Std.Associative (α := Elt 6 monoidTable) (· * ·) :=
  ⟨by decide +kernel⟩

-- The Brandt monoid of order six: the numbers `0, …, 5`, multiplied by the table `monoidTable`.
abbrev BrandtMonoid : Type := Elt 6 monoidTable

-- The element `5` is the unit of the Brandt monoid.
theorem brandt_unit : ∀ s : BrandtMonoid, 5 * s = s ∧ s * 5 = s := by decide +kernel

-- `u` and `v` have the same value in the Brandt monoid at every assignment.
def BrandtEq (u v : List ℕ) : Prop := ∀ z : ℕ → BrandtMonoid, value 5 z u = value 5 z v

-- The two sides of an identity of the Brandt monoid have the same value in it at every assignment.
theorem BrandtEq.of_sat {u v : List ℕ} (h : Sat BrandtMonoid u v) : BrandtEq u v := fun z => by
  apply WithOne.coe_injective
  rw [← ev_mul_unit_eq_value, ← ev_mul_unit_eq_value, h z]

-- If `u` and `v` have the same values in the Brandt monoid, then so have the words that arise from
-- them by keeping only the letters that satisfy `p`.
theorem BrandtEq.filter {u v : List ℕ} (h : BrandtEq u v) (p : ℕ → Bool) :
    BrandtEq (u.filter p) (v.filter p) := fun z => by
  have h1 : ∀ w : List ℕ, value 5 (fun i => if p i then z i else 5) w = value 5 z (w.filter p) :=
    value_filter brandt_unit (fun i hi => by simp [hi]) fun i hi => ite_eq_left hi
  rw [← h1, ← h1, h]

/-! ### Counting letters -/

-- The weight of an element: `1` for `a`, `-1` for `b`, and `0` for the others.
private def weight (s : BrandtMonoid) : ℤ := if s = 1 then 1 else if s = 2 then -1 else 0

private theorem weight_mul : ∀ s v : BrandtMonoid, (s = 1 ∨ s = 2 ∨ s = 5) → s * v ≠ 0 →
    weight (s * v) = weight s + weight v := by
  decide +kernel

private theorem weight_value {z : ℕ → BrandtMonoid} (hz : ∀ i, z i = 1 ∨ z i = 2 ∨ z i = 5)
    (w : List ℕ) (h : value 5 z w ≠ 0) :
    weight (value 5 z w) = (w.map fun i => weight (z i)).sum := by
  induction w with
  | nil =>
    have h1 : weight 5 = 0 := by decide +kernel
    exact h1
  | cons i w ih =>
    rw [value_cons] at h ⊢
    have h1 : value 5 z w ≠ 0 := fun h1 => h (by
      rw [h1]
      have h2 : ∀ s : BrandtMonoid, s * 0 = 0 := by decide +kernel
      exact h2 _)
    rw [weight_mul _ _ (hz i) h, ih h1, List.map_cons, List.sum_cons]

private theorem sum_weight {c d : ℕ} (hcd : c ≠ d) (w : List ℕ) :
    (w.map fun i => weight (if i = c then 1 else if i = d then 2 else 5)).sum =
      (w.count c : ℤ) - w.count d := by
  have h1 : weight 1 = 1 := by decide +kernel
  have h2 : weight 2 = -1 := by decide +kernel
  have h3 : weight 5 = 0 := by decide +kernel
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.map_cons, List.sum_cons, ih]
    by_cases hc : i = c
    · subst hc
      rw [ite_eq_left rfl, h1, List.count_cons_self, List.count_cons_of_ne hcd]
      omega
    · by_cases hd : i = d
      · subst hd
        rw [ite_eq_right hc, ite_eq_left rfl, h2, List.count_cons_self, List.count_cons_of_ne hc]
        omega
      · rw [ite_eq_right hc, ite_eq_right hd, h3, List.count_cons_of_ne hc,
          List.count_cons_of_ne hd, zero_add]

-- Let `c` and `d` be different letters, and let `u` and `v` have the same values in the Brandt
-- monoid. If `u` does not have the value `0` with `c` read as `1`, `d` as `2` and all other letters
-- as the unit, then the number of letters `c` minus the number of letters `d` is the same for `u`
-- and for `v`.
theorem BrandtEq.count_sub {u v : List ℕ} (h : BrandtEq u v) {c d : ℕ} (hcd : c ≠ d)
    (hu : value 5 (fun i => if i = c then (1 : BrandtMonoid) else if i = d then 2 else 5) u ≠ 0) :
    (v.count c : ℤ) - v.count d = u.count c - u.count d := by
  have hz : ∀ i, (if i = c then (1 : BrandtMonoid) else if i = d then 2 else 5) = 1 ∨
      (if i = c then (1 : BrandtMonoid) else if i = d then 2 else 5) = 2 ∨
        (if i = c then (1 : BrandtMonoid) else if i = d then 2 else 5) = 5 := by
    intro i
    by_cases h1 : i = c
    · simp [h1]
    · by_cases h2 : i = d
      · right; left; rw [ite_eq_right h1, ite_eq_left h2]
      · right; right; rw [ite_eq_right h1, ite_eq_right h2]
  have h1 := weight_value hz u hu
  have h2 := weight_value hz v (h _ ▸ hu)
  rw [← h, h1, sum_weight hcd, sum_weight hcd] at h2
  exact h2.symm

-- If `u` and `v` have the same values in the Brandt monoid, then every letter of `v` is a letter of
-- `u`.
theorem BrandtEq.mem_of_mem {u v : List ℕ} (h : BrandtEq u v) {c : ℕ} (hc : c ∈ v) : c ∈ u := by
  by_contra hu
  have h0 : ∀ s : BrandtMonoid, 0 * s = 0 ∧ s * 0 = 0 := by decide +kernel
  have h1 := h fun i => if i = c then 0 else 5
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hc
  rw [value_append brandt_unit, value_cons, ite_eq_left rfl, (h0 _).1, (h0 _).2] at h1
  have h2 : value 5 (fun i => if i = c then (0 : BrandtMonoid) else 5) u = 5 := by
    have h3 : u.filter (fun i => decide (i = c)) = [] := by
      simp only [List.filter_eq_nil_iff, decide_eq_true_eq]
      rintro j hj rfl
      exact hu hj
    rw [value_filter (p := fun i => decide (i = c)) brandt_unit (fun i hi => by
      simp only [decide_eq_false_iff_not] at hi
      simp [hi]) (fun _ _ => rfl), h3]
    rfl
  rw [h2] at h1
  exact absurd h1 (by decide +kernel)

/-! ### Short words -/

private theorem value_map {S α β : Type} [Semigroup S] (o : S) (z : β → S) (g : α → β)
    (w : List α) : value o z (w.map g) = value o (fun i => z (g i)) w := List.foldr_map

-- Let `U` be a word over the nonempty alphabet `Fin k` such that no other rearrangement of `U` has
-- the same values as `U` at all assignments in `T`, and let `u` be the image of `U` under an
-- injective renaming `g` of the letters. Then every rearrangement `v` of `u` with the same values
-- as `u` in the Brandt monoid is equal to `u`.
theorem eq_of_short {k : ℕ} [NeZero k] {U : List (Fin k)} {T : List (Fin k → BrandtMonoid)}
    (h : ∀ w ∈ U.permutations', (∀ z ∈ T, value 5 z w = value 5 z U) → w = U) {g : Fin k → ℕ}
    (hg : Function.Injective g) {u v : List ℕ} (hu : u = U.map g) (hp : v.Perm u)
    (hv : BrandtEq u v) : v = u := by
  obtain ⟨g', hg'⟩ := hg.hasLeftInverse
  have h1 : (v.map g').map g = v := by
    rw [List.map_map]
    refine (List.map_congr_left fun i hi => ?_).trans (List.map_id v)
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 (hu ▸ hp.mem_iff.1 hi)
    exact congrArg g (hg' j)
  have h2 : (U.map g).map g' = U := by
    rw [List.map_map]
    exact (List.map_congr_left fun i _ => hg' i).trans (List.map_id U)
  have h3 : (v.map g').Perm U := by
    rw [← h2, ← hu]
    exact hp.map g'
  have h4 := h _ (List.mem_permutations'.2 h3) fun z _ => by
    have h5 := hv fun i => z (g' i)
    rw [hu, value_map] at h5
    rw [value_map, ← h5]
    simp only [hg' _]
  rw [← h1, h4, hu]

end MathlibExt.Algebra.SemigroupIdentities.Internal
