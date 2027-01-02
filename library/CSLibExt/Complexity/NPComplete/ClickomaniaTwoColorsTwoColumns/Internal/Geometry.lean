/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal.Base

/-!
# Connected units and separating pairs on a board, by rows

Facts about groups on an arbitrary board, stated with the colors `colorAt` of explicit rows of
its first two columns: runs, two overlapping runs, the white unit of a gadget with its isolated
red tiles, contact across a gate, and paths that cannot cross a unit.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal

open MetaMathlibExt.Complexity.NPComplete.Clickomania

variable {B : Board}

theorem inGroup_trans {p q r : ℕ × ℕ} (h : InGroup B p q) (h' : InGroup B q r) : InGroup B p r :=
  Relation.ReflTransGen.trans h h'

theorem conn_run {c u k x : ℕ} (h : ∀ i < k, colorAt B (c, u + i) = some x) {i i' : ℕ} (hi : i < k)
    (hi' : i' < k) : InGroup B (c, u + i) (c, u + i') := by
  have key : ∀ i < k, InGroup B (c, u) (c, u + i) := fun i hi =>
    inGroup_run (B := B) (c := c) (r := u) (k := i) (x := x) (fun j hj => h j (by omega)) i le_rfl
  exact inGroup_trans (inGroup_symm (key i hi)) (key i' hi')

theorem conn_run' {c u k x : ℕ} (h : ∀ i < k, colorAt B (c, u + i) = some x) {r r' : ℕ}
    (h1 : u ≤ r) (h2 : r < u + k) (h1' : u ≤ r') (h2' : r' < u + k) :
    InGroup B (c, r) (c, r') := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le h1'
  exact conn_run h (by omega) (by omega)

/- Two runs of one color that share a row lie in one group. -/
theorem conn_two {u k v l x : ℕ} (h : ∀ i < k, colorAt B (0, u + i) = some x)
    (h' : ∀ i < l, colorAt B (1, v + i) = some x) (h1 : u < v + l) (h2 : v < u + k) {r r' : ℕ}
    (hr : u ≤ r) (hr' : r < u + k) (hs : v ≤ r') (hs' : r' < v + l) :
    InGroup B (0, r) (1, r') := by
  have hm1 : u ≤ max u v := le_max_left _ _
  have hm2 : v ≤ max u v := le_max_right _ _
  have hm3 : max u v < u + k := by rcases max_cases u v with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hm4 : max u v < v + l := by rcases max_cases u v with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  refine inGroup_trans (conn_run' h hr hr' hm1 hm3) (inGroup_trans ?_ (conn_run' h' hm2 hm4 hs hs'))
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hm1
  obtain ⟨i', hi'⟩ := Nat.exists_eq_add_of_le hm2
  exact inGroup_right (c := 0) (x := x) (by rw [hi]; exact h i (by omega))
    (by rw [hi']; exact h' i' (by omega))

section Unit

variable {l r Φ m : ℕ}

/- The colors of the white unit of a gadget with its alternating reds: it starts in row `l` on
the left and `r` on the right. -/
structure UnitC (B : Board) (l r Φ m : ℕ) : Prop where
  l1 : ∀ i < Φ + 1, colorAt B (0, l + i) = some 0
  l2 : ∀ i < 2 * Φ + 1, colorAt B (0, l + (Φ + 1) + i) = some (if i % 2 = 0 then 1 else 0)
  l3 : ∀ i < 4 * Φ + 2 * m + 6, colorAt B (0, l + (3 * Φ + 2) + i) = some 0
  r1 : ∀ i < 4 * Φ + 2, colorAt B (1, r + i) = some 0
  r2 : ∀ i < 2 * Φ + 2 * m + 5,
    colorAt B (1, r + (4 * Φ + 2) + i) = some (if i % 2 = 0 then 1 else 0)
  r3 : ∀ i < Φ + m + 3, colorAt B (1, r + (6 * Φ + 2 * m + 7) + i) = some 0

/- If its two columns are shifted by less than `Φ`, the white tiles of the unit lie in one group. -/
theorem UnitC.conn (h : UnitC B l r Φ m) (h1 : r < l + Φ) (h2 : l < r + Φ) :
    (∀ i < 7 * Φ + 2 * m + 8, colorAt B (0, l + i) = some 0 → InGroup B (0, l + i) (0, l)) ∧
    (∀ i < 7 * Φ + 3 * m + 10, colorAt B (1, r + i) = some 0 → InGroup B (1, r + i) (0, l)) := by
  -- the first right run meets the first and the third left run
  have a1 : ∀ i < 4 * Φ + 2, InGroup B (1, r + i) (0, l) := fun i hi =>
    inGroup_symm
      (conn_two h.l1 h.r1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have a3 : ∀ i < 4 * Φ + 2 * m + 6, InGroup B (0, l + (3 * Φ + 2) + i) (0, l) := fun i hi =>
    inGroup_trans
      (conn_two (r' := r) h.l3 h.r1 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)) (a1 0 (by omega))
  constructor
  · intro i hi hc
    rcases Nat.lt_or_ge i (Φ + 1) with hi1 | hi1
    · exact conn_run h.l1 hi1 (i' := 0) (by omega)
    rcases Nat.lt_or_ge i (3 * Φ + 2) with hi2 | hi2
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show r ≤ l + i by omega)
      refine inGroup_trans (inGroup_right (c := 0) hc ?_) (hk ▸ a1 k (by omega))
      rw [hk]; exact h.r1 k (by omega)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi2
      rw [← Nat.add_assoc]
      exact a3 k (by omega)
  · intro i hi hc
    rcases Nat.lt_or_ge i (4 * Φ + 2) with hi1 | hi1
    · exact a1 i hi1
    rcases Nat.lt_or_ge i (6 * Φ + 2 * m + 7) with hi2 | hi2
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show l + (3 * Φ + 2) ≤ r + i by omega)
      refine inGroup_trans (inGroup_symm (inGroup_right (c := 0) (r := r + i) ?_ hc))
        (hk ▸ a3 k (by omega))
      rw [hk]; exact h.l3 k (by omega)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi2
      rw [← Nat.add_assoc]
      exact inGroup_trans
        (inGroup_symm (conn_two (r := l + (3 * Φ + 2) + (4 * Φ + 2 * m + 5)) h.l3 h.r3
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))) (a3 _ (by omega))

/- Under the same condition, the alternating reds of the unit touch no red tile. -/
theorem UnitC.isol_left (h : UnitC B l r Φ m) (h1 : r < l + Φ) (h2 : l < r + Φ) {i : ℕ}
    (hi : i < 2 * Φ + 1) (hp : i % 2 = 0) (q : ℕ × ℕ) :
    ¬ SameColorAdj B (0, l + (Φ + 1) + i) q := by
  rintro ⟨-, he, hadj⟩
  rw [h.l2 i hi, ite_eq_left hp] at he
  obtain ⟨c, s⟩ := q
  simp only at hadj
  rcases hadj with ⟨rfl, hs | hs⟩ | ⟨rfl, hc | hc⟩
  · rcases Nat.lt_or_ge (i + 1) (2 * Φ + 1) with h' | h'
    · rw [← hs, show l + (Φ + 1) + i + 1 = l + (Φ + 1) + (i + 1) by omega, h.l2 _ h',
        ite_eq_right (by omega)] at he
      simp at he
    · rw [← hs, show l + (Φ + 1) + i + 1 = l + (3 * Φ + 2) + 0 by omega, h.l3 _ (by omega)] at he
      simp at he
  · rcases Nat.eq_zero_or_pos i with rfl | h'
    · rw [show s = l + Φ by omega, h.l1 _ (by omega)] at he
      simp at he
    · rw [show s = l + (Φ + 1) + (i - 1) by omega, h.l2 _ (by omega), ite_eq_right (by omega)] at he
      simp at he
  · obtain rfl : c = 1 := by omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show r ≤ l + (Φ + 1) + i by omega)
    rw [hk, h.r1 k (by omega)] at he
    simp at he
  · omega

theorem UnitC.isol_right (h : UnitC B l r Φ m) (h1 : r < l + Φ) (h2 : l < r + Φ) {i : ℕ}
    (hi : i < 2 * Φ + 2 * m + 5) (hp : i % 2 = 0) (hB : ∀ s, colorAt B (2, s) = none) (q : ℕ × ℕ) :
    ¬ SameColorAdj B (1, r + (4 * Φ + 2) + i) q := by
  rintro ⟨-, he, hadj⟩
  rw [h.r2 i hi, ite_eq_left hp] at he
  obtain ⟨c, s⟩ := q
  simp only at hadj
  rcases hadj with ⟨rfl, hs | hs⟩ | ⟨rfl, hc | hc⟩
  · rcases Nat.lt_or_ge (i + 1) (2 * Φ + 2 * m + 5) with h' | h'
    · rw [← hs, show r + (4 * Φ + 2) + i + 1 = r + (4 * Φ + 2) + (i + 1) by omega, h.r2 _ h',
        ite_eq_right (by omega)] at he
      simp at he
    · rw [← hs, show r + (4 * Φ + 2) + i + 1 = r + (6 * Φ + 2 * m + 7) + 0 by omega,
        h.r3 _ (by omega)] at he
      simp at he
  · rcases Nat.eq_zero_or_pos i with rfl | h'
    · rw [show s = r + (4 * Φ + 1) by omega, h.r1 _ (by omega)] at he
      simp at he
    · rw [show s = r + (4 * Φ + 2) + (i - 1) by omega, h.r2 _ (by omega),
        ite_eq_right (by omega)] at he
      simp at he
  · obtain rfl : c = 2 := by omega
    rw [hB] at he
    simp at he
  · obtain rfl : c = 0 := by omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show l + (3 * Φ + 2) ≤ r + (4 * Φ + 2) + i by omega)
    rw [hk, h.l3 k (by omega)] at he
    simp at he

end Unit

/- Two white units, one above the other, whose facing runs have length at least `K`. The lower
unit ends just below the rows `u` (left) and `v` (right); between lie `p` red rows on the left,
`q` on the right. Unless the red pair keeps them apart, a tile of the lower unit and one of the
upper unit lie in one group. -/
theorem contact {u v p q K : ℕ} (hu : K ≤ u) (hv : K ≤ v) (hK : 0 < K)
    (h1 : ∀ r, u ≤ r + K → r < u → colorAt B (0, r) = some 0)
    (h2 : ∀ r, v ≤ r + K → r < v → colorAt B (1, r) = some 0)
    (h3 : ∀ r, u + p ≤ r → r < u + p + K → colorAt B (0, r) = some 0)
    (h4 : ∀ r, v + q ≤ r → r < v + q + K → colorAt B (1, r) = some 0)
    (hd1 : v ≤ u + p + K) (hd2 : u ≤ v + q + K)
    (hopen : p = 0 ∨ q = 0 ∨ u + p + 1 ≤ v ∨ v + q + 1 ≤ u) :
    ∃ a b : ℕ × ℕ, ((a.1 = 0 ∧ u ≤ a.2 + K ∧ a.2 < u) ∨ (a.1 = 1 ∧ v ≤ a.2 + K ∧ a.2 < v)) ∧
      ((b.1 = 0 ∧ u + p ≤ b.2 ∧ b.2 < u + p + K) ∨ (b.1 = 1 ∧ v + q ≤ b.2 ∧ b.2 < v + q + K)) ∧
      InGroup B a b := by
  rcases hopen with rfl | rfl | h | h
  · obtain ⟨k, rfl⟩ : ∃ k, u = k + 1 := ⟨u - 1, by omega⟩
    exact ⟨(0, k), (0, k + 1), .inl ⟨rfl, by simp only; omega, by simp⟩,
      .inl ⟨rfl, by simp, by simp; omega⟩,
      inGroup_up (h1 k (by omega) (by omega)) (h3 (k + 1) (by omega) (by omega))⟩
  · obtain ⟨k, rfl⟩ : ∃ k, v = k + 1 := ⟨v - 1, by omega⟩
    exact ⟨(1, k), (1, k + 1), .inr ⟨rfl, by simp only; omega, by simp⟩,
      .inr ⟨rfl, by simp, by simp; omega⟩,
      inGroup_up (h2 k (by omega) (by omega)) (h4 (k + 1) (by omega) (by omega))⟩
  · exact ⟨(1, u + p), (0, u + p), .inr ⟨rfl, by simp only; omega, by simp only; omega⟩,
      .inl ⟨rfl, le_rfl, by simp only; omega⟩,
      inGroup_symm (inGroup_right (c := 0) (h3 (u + p) (by omega) (by omega))
        (h2 (u + p) (by omega) (by omega)))⟩
  · exact ⟨(0, v + q), (1, v + q), .inl ⟨rfl, by simp only; omega, by simp only; omega⟩,
      .inr ⟨rfl, le_rfl, by simp only; omega⟩,
      inGroup_right (c := 0) (h1 (v + q) (by omega) (by omega)) (h4 (v + q) (by omega) (by omega))⟩

/- A path of one color that uses no tile in the rows from `u` to `u'` on the left and from `v` to
`v'` on the right cannot get past these rows, if the two ranges meet. -/
theorem no_cross {u u' v v' : ℕ} {p q : ℕ × ℕ} (h : InGroup B p q)
    (hL : ∀ r, u ≤ r → r < u' → InGroup B p (0, r) → False)
    (hR : ∀ r, v ≤ r → r < v' → InGroup B p (1, r) → False)
    (h1 : u ≤ v') (h2 : v ≤ u') (hu : u < u') (hv : v < v')
    (hB : ∀ c s, colorAt B (c + 2, s) = none)
    (hp : (p.1 = 0 ∧ p.2 < u) ∨ (p.1 = 1 ∧ p.2 < v)) :
    (q.1 = 0 ∧ q.2 < u) ∨ (q.1 = 1 ∧ q.2 < v) := by
  induction h with
  | refl => exact hp
  | @tail b c hb hbc ih =>
    have hc := Relation.ReflTransGen.tail hb hbc
    obtain ⟨c0, r0⟩ := c
    obtain ⟨b0, s0⟩ := b
    obtain ⟨hs, he, hadj⟩ := hbc
    simp only at ih hadj ⊢
    rcases hadj with ⟨rfl, hs' | hs'⟩ | ⟨rfl, hc' | hc'⟩
    · rcases ih with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · rcases Nat.lt_or_ge r0 u with h' | h'
        · exact .inl ⟨rfl, h'⟩
        · exact (hL r0 h' (by omega) hc).elim
      · rcases Nat.lt_or_ge r0 v with h' | h'
        · exact .inr ⟨rfl, h'⟩
        · exact (hR r0 h' (by omega) hc).elim
    · rcases ih with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact .inl ⟨rfl, by omega⟩
      · exact .inr ⟨rfl, by omega⟩
    · rcases ih with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · obtain rfl : c0 = 1 := by omega
        rcases Nat.lt_or_ge s0 v with h' | h'
        · exact .inr ⟨rfl, h'⟩
        · exact (hR s0 h' (by omega) hc).elim
      · obtain rfl : c0 = 0 + 2 := by omega
        rw [he, hB] at hs
        simp at hs
    · rcases ih with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · omega
      · obtain rfl : c0 = 0 := by omega
        rcases Nat.lt_or_ge s0 u with h' | h'
        · exact .inl ⟨rfl, h'⟩
        · exact (hL s0 h' (by omega) hc).elim

end MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal
