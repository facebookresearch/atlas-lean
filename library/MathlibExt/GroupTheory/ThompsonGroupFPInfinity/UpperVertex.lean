/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ThompsonGroupFPInfinity.NormalForm

/-!
# Adjoining the first split at an upper vertex

In the inverse positive monoid, completing all splits of a cube based at
`u⁻¹` reaches the inverse of `word l.reverse * u`. If its first normal index
is `m`, every incident label is at least `m`. If the cell omits `m`, one
can prepend `m` and obtain a larger cell with the same upper vertex.
-/

@[expose] public section

namespace ThompsonPositive

/-- Positive coordinate of the upper vertex of a cube in the inverse positive monoid. -/
def topWord (l : List ℕ) (u : PositiveMonoid) : PositiveMonoid := word l.reverse * u

private def above (m : ℕ) : List ℕ → Prop
  | [] => True
  | i :: _ => m ≤ i

private theorem above_prepend {m i : ℕ} {l : List ℕ} :
    above m (prepend i l) ↔ m ≤ i ∧ above m l := by
  cases l with
  | nil => simp [above, prepend]
  | cons j l =>
    by_cases hij : i ≤ j <;> simp only [prepend, hij, ite_true, ite_false, above] <;> omega

private theorem above_word_mul {m : ℕ} {l : List ℕ} {u : PositiveMonoid} :
    above m (normalForm (word l * u)) ↔ (∀ i ∈ l, m ≤ i) ∧ above m (normalForm u) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [word_cons, mul_assoc, normalForm_gen_mul, above_prepend, ih, List.forall_mem_cons,
      and_assoc]

private theorem head_prepend {m i : ℕ} (h : m < i) {l : List ℕ} :
    (prepend i l).head? = some m ↔ l.head? = some m := by
  cases l with
  | nil => simp [prepend, Nat.ne_of_gt h]
  | cons j l =>
    by_cases hij : i ≤ j <;> simp only [prepend, hij, ite_true, ite_false, List.head?_cons,
      Option.some.injEq]
    omega

private theorem head_word_mul {m : ℕ} {l : List ℕ} (h : ∀ i ∈ l, m < i) {u : PositiveMonoid} :
    (normalForm (word l * u)).head? = some m ↔ (normalForm u).head? = some m := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi, ht⟩ := List.forall_mem_cons.mp h
    simp only [word_cons, mul_assoc, normalForm_gen_mul, head_prepend hi, ih ht]

/-- Every direction at the upper vertex is at least the first index of its normal form. -/
theorem first_le_direction {m : ℕ} {l : List ℕ} {u : PositiveMonoid}
    (h : (normalForm (topWord l u)).head? = some m) : ∀ i ∈ l, m ≤ i := by
  have ha : above m (normalForm (topWord l u)) := by
    cases e : normalForm (topWord l u) with
    | nil => simp [e] at h
    | cons j t => simpa [above] using le_of_eq (by simpa [e] using h.symm : m = j)
  simpa only [List.mem_reverse] using ((above_word_mul (l := l.reverse) (u := u)).mp ha).1

/-- A cube omitting the first normal split at its upper vertex can be extended by that split.
The new base is positive and the upper vertex is unchanged. -/
theorem extend_at_top {m : ℕ} {l : List ℕ} {u : PositiveMonoid}
    (h : (normalForm (topWord l u)).head? = some m) (hm : m ∉ l) :
    ∃ v, u = gen m * v ∧ topWord (m :: l) v = topWord l u := by
  have hk : ∀ i ∈ l.reverse, m < i := by
    intro i hi
    rw [List.mem_reverse] at hi
    exact lt_of_le_of_ne (first_le_direction h i hi) (fun e ↦ hm (e ▸ hi))
  have hu := (head_word_mul hk (u := u)).mp h
  obtain ⟨t, ht⟩ : ∃ t, normalForm u = m :: t := by
    cases e : normalForm u with
    | nil => simp [e] at hu
    | cons i t =>
      obtain rfl : i = m := by simpa [e] using hu
      exact ⟨t, rfl⟩
  have e : u = gen m * word t := by rw [← word_cons, ← ht, word_normalForm]
  refine ⟨word t, e, ?_⟩
  simp only [topWord, List.reverse_cons, word, List.map_append, List.prod_append,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc, e]

end ThompsonPositive
