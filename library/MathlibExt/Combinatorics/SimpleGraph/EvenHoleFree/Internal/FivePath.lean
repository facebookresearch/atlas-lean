/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.EvenHoleFree.Internal.ListPath
import Mathlib.Tactic.IntervalCases

/-!
# Induced paths with five vertices in the neighbourhood of a vertex

In an even-hole-free graph, let `f 0, …, f 4` be an induced path in the neighbourhood of a vertex
`z` (`IsFivePath`). The results of this file constrain the neighbours of its vertices on an induced
path apart from `z`.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/- `f 0, …, f 4` is an induced path in the neighbourhood of `z`. -/
structure IsFivePath (G : SimpleGraph V) (z : V) (f : ℕ → V) : Prop where
  path : G.IsIndPath f 4
  hub : ∀ i ≤ 4, G.Adj z (f i)

/-- A path with one vertex added at each end. -/
private theorem IsIndPath.extend {q : ℕ → V} {s l : ℕ} {c d : V}
    (hq : G.IsIndPath (fun i ↦ q (s + i)) l)
    (hc : ∀ i ≤ l, q (s + i) ≠ c ∧ (G.Adj (q (s + i)) c ↔ i = 0))
    (hd : ∀ i ≤ l, q (s + i) ≠ d ∧ (G.Adj (q (s + i)) d ↔ i = l)) (hcd : c ≠ d)
    (hcd' : ¬ G.Adj c d) :
    G.IsIndPath (fun i ↦ if i = 0 then c else if i ≤ l + 1 then q (s + (i - 1)) else d)
      (l + 2) := by
  intro i j hij hj
  simp only [show ¬ j = 0 by omega, ite_false]
  by_cases hi : i = 0
  · subst hi
    simp only [ite_true]
    split_ifs with h1
    · have := hc (j - 1) (by omega)
      exact ⟨this.1.symm, by rw [G.adj_comm, this.2]; omega⟩
    · exact ⟨hcd, iff_of_false hcd' (by omega)⟩
  · simp only [ite_eq_right hi, ite_eq_left (show i ≤ l + 1 by omega)]
    split_ifs with h1
    · have := hq (i - 1) (j - 1) (by omega) (by omega)
      exact ⟨this.1, by rw [this.2]; omega⟩
    · have := hd (i - 1) (by omega)
      exact ⟨this.1, by rw [this.2]; omega⟩

namespace IsFivePath

variable {z : V} {f : ℕ → V} (F : G.IsFivePath z f)

include F

theorem symm : G.IsFivePath z (fun i ↦ f (4 - i)) :=
  ⟨F.path.reverse, fun i _ ↦ F.hub _ (by omega)⟩

theorem far {x y : ℕ} (hx : x ≤ 4) (hy : y ≤ 4) (h : x + 2 ≤ y ∨ y + 2 ≤ x) :
    f x ≠ f y ∧ ¬ G.Adj (f x) (f y) :=
  ⟨F.path.ne hx hy (by omega), by rw [F.path.adj_iff hx hy]; omega⟩

theorem not_two (hG : G.EvenHoleFree) {w : V} (hw : w ≠ z ∧ ¬ G.Adj z w) {x y : ℕ} (hx : x ≤ 4)
    (hy : y ≤ 4) (h : x + 2 ≤ y ∨ y + 2 ≤ x) (h1 : G.Adj w (f x)) (h2 : G.Adj w (f y)) : False := by
  have := F.far hx hy h
  rcases hG.not_square h1 (F.hub x hx).symm (F.hub y hy) h2.symm hw.1 this.1 with h' | h'
  · exact hw.2 h'.symm
  · exact this.2 h'

variable {q : ℕ → V} {m : ℕ}

/- A segment of an induced path apart from `z`, on which only the first vertex is adjacent to `f x`
and only the last one to `f y`, has odd length if `f x` and `f y` are distinct and not
consecutive. -/
theorem odd_far (hG : G.EvenHoleFree) (hq : G.IsIndPath q m)
    (hz : ∀ i ≤ m, q i ≠ z ∧ ¬ G.Adj z (q i)) (x y s e : ℕ) (hx : x ≤ 4) (hy : y ≤ 4)
    (h : x + 2 ≤ y ∨ y + 2 ≤ x) (hse : s ≤ e) (he : e ≤ m)
    (h1 : ∀ i, s ≤ i → i ≤ e → (G.Adj (q i) (f x) ↔ i = s))
    (h2 : ∀ i, s ≤ i → i ≤ e → (G.Adj (q i) (f y) ↔ i = e)) : (e - s) % 2 = 1 := by
  have hf := F.far hx hy h
  have ne : ∀ i ≤ m, ∀ t ≤ 4, q i ≠ f t := fun i hi t ht h' ↦ (hz i hi).2 (h' ▸ F.hub t ht)
  have hp := (hq.segment (show s + (e - s) ≤ m by omega)).extend (c := f x) (d := f y)
    (fun i hi ↦ ⟨ne _ (by omega) x hx, by rw [h1 _ (by omega) (by omega)]; omega⟩)
    (fun i hi ↦ ⟨ne _ (by omega) y hy, by rw [h2 _ (by omega) (by omega)]; omega⟩) hf.1 hf.2
  have := hG.odd_add hp (isIndPath_zero fun _ ↦ z) (by omega) (fun i hi j hj ↦ by
      split_ifs
      · exact (F.hub x hx).ne.symm
      · exact (hz _ (by omega)).1
      · exact (F.hub y hy).ne.symm) (fun i hi j hj ↦ by
      split_ifs
      · simp only [(F.hub x hx).symm, true_iff]; omega
      · refine iff_of_false (fun h' ↦ (hz _ (by omega)).2 h'.symm) (by omega)
      · simp only [(F.hub y hy).symm, true_iff]; omega)
  rw [Nat.odd_iff] at this
  omega

/- A segment of an induced path apart from `z`, on which only the first vertex is adjacent to `f x`
and only the last one to `f y`, has even length if `f x` and `f y` are consecutive. -/
theorem even_near (hG : G.EvenHoleFree) (hq : G.IsIndPath q m)
    (hz : ∀ i ≤ m, q i ≠ z ∧ ¬ G.Adj z (q i)) (x y s e : ℕ) (hx : x ≤ 4) (hy : y ≤ 4)
    (h : y = x + 1 ∨ x = y + 1) (hse : s ≤ e) (he : e ≤ m)
    (h1 : ∀ i, s ≤ i → i ≤ e → (G.Adj (q i) (f x) ↔ i = s))
    (h2 : ∀ i, s ≤ i → i ≤ e → (G.Adj (q i) (f y) ↔ i = e)) : (e - s) % 2 = 0 := by
  by_cases h0 : e = s
  · simp [h0]
  have ne : ∀ i ≤ m, ∀ t ≤ 4, q i ≠ f t := fun i hi t ht h' ↦ (hz i hi).2 (h' ▸ F.hub t ht)
  have hadj : G.Adj (f y) (f x) := by rw [F.path.adj_iff hy hx]; omega
  have hp : G.IsIndPath (fun i ↦ if i = 0 then f y else f x) 1 := by
    intro i j hij hj
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    simpa using ⟨hadj.ne, hadj⟩
  have := hG.odd_add (hq.segment (show s + (e - s) ≤ m by omega)) hp (by omega)
    (fun i hi j hj ↦ by
      split_ifs
      · exact ne _ (by omega) y hy
      · exact ne _ (by omega) x hx) (fun i hi j hj ↦ by
      split_ifs
      · rw [h2 _ (by omega) (by omega)]; omega
      · rw [h1 _ (by omega) (by omega)]; omega)
  rw [Nat.odd_iff] at this
  omega

/-- A segment of an induced path apart from `z`, on which exactly the two ends are adjacent to
`f x`, has odd length. -/
private theorem odd_same (hG : G.EvenHoleFree) (hq : G.IsIndPath q m)
    (hz : ∀ i ≤ m, q i ≠ z ∧ ¬ G.Adj z (q i)) (x s e : ℕ) (hx : x ≤ 4) (hse : s < e) (he : e ≤ m)
    (h1 : ∀ i, s ≤ i → i ≤ e → (G.Adj (q i) (f x) ↔ i = s ∨ i = e)) : (e - s) % 2 = 1 := by
  by_cases h0 : e = s + 1
  · subst h0; omega
  have := hG.odd_of_apex (hq.segment (show s + (e - s) ≤ m by omega)) (by omega) (z := f x)
    (fun i hi h' ↦ (hz _ (by omega)).2 (h' ▸ F.hub x hx))
    (fun i hi ↦ by rw [G.adj_comm, h1 _ (by omega) (by omega)]; omega)
  exact Nat.odd_iff.1 this

/-- An induced path apart from `z` does not contain two segments apart from each other, each joining
a neighbour of `f x` to one of `f y` and having no other neighbours of these vertices, if `f x` and
`f y` are not consecutive. -/
private theorem no_two_segments (hG : G.EvenHoleFree) (hq : G.IsIndPath q m)
    (hz : ∀ i ≤ m, q i ≠ z ∧ ¬ G.Adj z (q i)) (x y s e s' e' : ℕ) (hx : x ≤ 4) (hy : y ≤ 4)
    (h : x + 2 ≤ y ∨ y + 2 ≤ x) (hse : s ≤ e) (hes : e + 2 ≤ s') (hse' : s' ≤ e') (he : e' ≤ m)
    (h1 : ∀ i, s ≤ i → i ≤ e → (G.Adj (q i) (f x) ↔ i = s))
    (h2 : ∀ i, s ≤ i → i ≤ e → (G.Adj (q i) (f y) ↔ i = e))
    (h4 : (∀ i, s' ≤ i → i ≤ e' → ((G.Adj (q i) (f x) ↔ i = s') ∧ (G.Adj (q i) (f y) ↔ i = e'))) ∨
      ∀ i, s' ≤ i → i ≤ e' → ((G.Adj (q i) (f x) ↔ i = e') ∧ (G.Adj (q i) (f y) ↔ i = s'))) :
    False := by
  have o1 := F.odd_far hG hq hz x y s e hx hy h hse (by omega) h1 h2
  have hf := F.far hx hy h
  have ne : ∀ i ≤ m, ∀ t ≤ 4, q i ≠ f t := fun i hi t ht h' ↦ (hz i hi).2 (h' ▸ F.hub t ht)
  have hp := (hq.segment (show s + (e - s) ≤ m by omega)).extend (c := f x) (d := f y)
    (fun i hi ↦ ⟨ne _ (by omega) x hx, by rw [h1 _ (by omega) (by omega)]; omega⟩)
    (fun i hi ↦ ⟨ne _ (by omega) y hy, by rw [h2 _ (by omega) (by omega)]; omega⟩) hf.1 hf.2
  have mid : ∀ i ≤ e - s, ∀ j ≤ e' - s', q (s + i) ≠ q (s' + j) ∧
      ¬ G.Adj (q (s + i)) (q (s' + j)) := by
    intro i hi j hj
    have := hq (s + i) (s' + j) (by omega) (by omega)
    exact ⟨this.1, by rw [this.2]; omega⟩
  rcases h4 with h4 | h4
  · have o2 := F.odd_far hG hq hz x y s' e' hx hy h hse' he (fun i a b ↦ (h4 i a b).1)
      (fun i a b ↦ (h4 i a b).2)
    have := hG.odd_add hp (hq.segment (show s' + (e' - s') ≤ m by omega)).reverse (by omega)
      (fun i hi j hj ↦ by
        split_ifs
        · exact (ne _ (by omega) x hx).symm
        · exact (mid _ (by omega) _ (by omega)).1
        · exact (ne _ (by omega) y hy).symm) (fun i hi j hj ↦ by
        split_ifs
        · rw [G.adj_comm, (h4 _ (by omega) (by omega)).1]; omega
        · exact iff_of_false (mid _ (by omega) _ (by omega)).2 (by omega)
        · rw [G.adj_comm, (h4 _ (by omega) (by omega)).2]; omega)
    rw [Nat.odd_iff] at this
    omega
  · have o2 := F.odd_far hG hq hz y x s' e' hy hx (by omega) hse' he (fun i a b ↦ (h4 i a b).2)
      (fun i a b ↦ (h4 i a b).1)
    have := hG.odd_add hp (hq.segment (show s' + (e' - s') ≤ m by omega)) (by omega)
      (fun i hi j hj ↦ by
        split_ifs
        · exact (ne _ (by omega) x hx).symm
        · exact (mid _ (by omega) _ (by omega)).1
        · exact (ne _ (by omega) y hy).symm) (fun i hi j hj ↦ by
        split_ifs
        · rw [G.adj_comm, (h4 _ (by omega) (by omega)).1]; omega
        · exact iff_of_false (mid _ (by omega) _ (by omega)).2 (by omega)
        · rw [G.adj_comm, (h4 _ (by omega) (by omega)).2]; omega)
    rw [Nat.odd_iff] at this
    omega

/- An induced path apart from `z`, from its only neighbour of `f 1` to its only neighbour of `f 4`
and without neighbours of `f 2`, has a neighbour of `f 3` after its first vertex. -/
theorem exists_three (hG : G.EvenHoleFree) (hq : G.IsIndPath q m)
    (hz : ∀ i ≤ m, q i ≠ z ∧ ¬ G.Adj z (q i)) (s : ℕ) (hs : s ≤ m)
    (h1 : ∀ i, s ≤ i → i ≤ m → (G.Adj (q i) (f 1) ↔ i = s))
    (h2 : ∀ i, s ≤ i → i ≤ m → ¬ G.Adj (q i) (f 2))
    (h4 : ∀ i, s ≤ i → i ≤ m → (G.Adj (q i) (f 4) ↔ i = m)) :
    ∃ i, s < i ∧ i ≤ m ∧ G.Adj (q i) (f 3) := by
  by_contra! hc
  have h3 : ∀ i, s ≤ i → i ≤ m → ¬ G.Adj (q i) (f 3) := by
    intro i hi1 hi2 h
    rcases hi1.lt_or_eq with h' | rfl
    · exact hc i h' hi2 h
    · exact F.not_two hG (hz _ hi2) (by omega) (by omega) (by omega) ((h1 s le_rfl hs).2 rfl) h
  have o1 := F.odd_far hG hq hz 1 4 s m (by omega) (by omega) (by omega) hs le_rfl h1 h4
  have := hG.odd_add (hq.segment (show s + (m - s) ≤ m by omega))
    (F.path.segment (show 1 + 3 ≤ 4 by omega)).reverse (by omega)
    (fun i hi j hj h' ↦ (hz _ (by omega)).2 (h' ▸ F.hub _ (by omega))) (fun i hi j hj ↦ by
      interval_cases j
      · rw [show 1 + (3 - 0) = 4 by omega, h4 _ (by omega) (by omega)]; omega
      · exact iff_of_false (h3 _ (by omega) (by omega)) (by omega)
      · exact iff_of_false (h2 _ (by omega) (by omega)) (by omega)
      · rw [show 1 + (3 - 3) = 1 by omega, h1 _ (by omega) (by omega)]; omega)
  rw [Nat.odd_iff] at this
  omega

end IsFivePath

/-- The first index in a range with a given property. -/
private theorem first_index {p : ℕ → Prop} {s e : ℕ} (h : ∃ i, s ≤ i ∧ i ≤ e ∧ p i) :
    ∃ i, s ≤ i ∧ i ≤ e ∧ p i ∧ ∀ j, s ≤ j → j < i → ¬ p j := by
  classical
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec h
  exact ⟨_, h1, h2, h3, fun j hj hj' hp ↦ Nat.find_min h hj' ⟨hj, by omega, hp⟩⟩

/-- The last index in a range with a given property. -/
private theorem last_index {p : ℕ → Prop} {s e : ℕ} (h : ∃ i, s ≤ i ∧ i ≤ e ∧ p i) :
    ∃ i, s ≤ i ∧ i ≤ e ∧ p i ∧ ∀ j, i < j → j ≤ e → ¬ p j := by
  obtain ⟨i, h1, h2, h3⟩ := h
  obtain ⟨j, h4, h5, h6, h7⟩ := first_index (p := fun j ↦ p (e - j)) (s := 0) (e := e - s)
    ⟨e - i, by omega, by omega, by rw [show e - (e - i) = i by omega]; exact h3⟩
  refine ⟨e - j, by omega, by omega, h6, fun k hk hk' hp ↦ h7 (e - k) (by omega) (by omega) ?_⟩
  rw [show e - (e - k) = k by omega]; exact hp

namespace IsFivePath

variable {z : V} {f : ℕ → V} (F : G.IsFivePath z f) {q : ℕ → V} {m : ℕ}

include F

/- An induced path from a neighbour of `f 2` to a neighbour of `f 4`, with no other neighbours of
these vertices, has no neighbour of `f 1` after its first vertex; and it has no neighbour of `f 3`
if its first vertex is a neighbour of `f 1`. -/
theorem marks (hG : G.EvenHoleFree) (hq : G.IsIndPath q m)
    (hz : ∀ i ≤ m, q i ≠ z ∧ ¬ G.Adj z (q i)) (h2 : ∀ i ≤ m, G.Adj (q i) (f 2) ↔ i = 0)
    (h4 : ∀ i ≤ m, G.Adj (q i) (f 4) ↔ i = m) :
    (∀ i, 1 ≤ i → i ≤ m → ¬ G.Adj (q i) (f 1)) ∧
    (G.Adj (q 0) (f 1) → ∀ i ≤ m, ¬ G.Adj (q i) (f 3)) := by
  have n13 : ∀ i ≤ m, G.Adj (q i) (f 1) → ¬ G.Adj (q i) (f 3) := fun i hi h h' ↦
    F.not_two hG (hz i hi) (by omega) (by omega) (by omega) h h'
  have o24 := F.odd_far hG hq hz 2 4 0 m (by omega) (by omega) (by omega) (by omega) le_rfl
    (fun i _ hi ↦ h2 i hi) (fun i _ hi ↦ h4 i hi)
  have first : ∀ i, 1 ≤ i → i ≤ m → ¬ G.Adj (q i) (f 1) := by
    intro i hi1 hi2 hi
    obtain ⟨x, hx1, hxm, hx, hx'⟩ := last_index (p := fun i ↦ G.Adj (q i) (f 1)) ⟨i, hi1, hi2, hi⟩
    have hx1' : ∀ i, x ≤ i → i ≤ m → (G.Adj (q i) (f 1) ↔ i = x) := fun i h h' ↦
      ⟨fun a ↦ by by_contra hc; exact hx' i (by omega) h' a, by rintro rfl; exact hx⟩
    have o14 := F.odd_far hG hq hz 1 4 x m (by omega) (by omega) (by omega) hxm le_rfl hx1'
      (fun i _ hi ↦ h4 i hi)
    obtain ⟨y', hy1, hy2, hy3⟩ := F.exists_three hG hq hz x hxm hx1'
      (fun i hi hi' h ↦ by have := (h2 i hi').1 h; omega) (fun i _ hi ↦ h4 i hi)
    obtain ⟨y, hxy, hym, hy, hy'⟩ := first_index (p := fun i ↦ G.Adj (q i) (f 3))
      ⟨y', hy1.le, hy2, hy3⟩
    have hxy' : x < y := by
      rcases hxy.lt_or_eq with h | rfl
      · exact h
      · exact absurd hy (n13 _ hxm hx)
    have hS1 : ∀ i, x ≤ i → i ≤ y → (G.Adj (q i) (f 1) ↔ i = x) := fun i h h' ↦
      hx1' i h (by omega)
    have hS3 : ∀ i, x ≤ i → i ≤ y → (G.Adj (q i) (f 3) ↔ i = y) := fun i h h' ↦
      ⟨fun a ↦ by by_contra hc; exact hy' i h (by omega) a, by rintro rfl; exact hy⟩
    have oS := F.odd_far hG hq hz 1 3 x y (by omega) (by omega) (by omega) hxy hym hS1 hS3
    by_cases hb : ∃ i, 0 ≤ i ∧ i ≤ x ∧ G.Adj (q i) (f 3)
    · obtain ⟨y₀, -, hy₀x, hy₀, hy₀'⟩ := last_index hb
      have hy₀x' : y₀ ≠ x := by rintro rfl; exact n13 _ hxm hx hy₀
      have o33 := F.odd_same hG hq hz 3 y₀ y (by omega) (by omega) hym fun i h h' ↦ by
        constructor
        · intro a
          by_contra hc
          by_cases hix : i ≤ x
          · exact hy₀' i (by omega) hix a
          · exact hy' i (by omega) (by omega) a
        · rintro (rfl | rfl)
          exacts [hy₀, hy]
      obtain ⟨x₀, hx₀1, hx₀2, hx₀, hx₀'⟩ := first_index (p := fun i ↦ G.Adj (q i) (f 1))
        ⟨x, hy₀x, le_rfl, hx⟩
      have hyx₀ : y₀ ≠ x₀ := by rintro rfl; exact n13 _ (by omega) hx₀ hy₀
      have hT3 : ∀ i, y₀ ≤ i → i ≤ x₀ → (G.Adj (q i) (f 3) ↔ i = y₀) := fun i h h' ↦
        ⟨fun a ↦ by by_contra hc; exact hy₀' i (by omega) (by omega) a, by rintro rfl; exact hy₀⟩
      have hT1 : ∀ i, y₀ ≤ i → i ≤ x₀ → (G.Adj (q i) (f 1) ↔ i = x₀) := fun i h h' ↦
        ⟨fun a ↦ by by_contra hc; exact hx₀' i (by omega) (by omega) a, by rintro rfl; exact hx₀⟩
      have oT := F.odd_far hG hq hz 3 1 y₀ x₀ (by omega) (by omega) (by omega) hx₀1 (by omega)
        hT3 hT1
      by_cases hc : ∃ i, 0 ≤ i ∧ i ≤ y₀ ∧ G.Adj (q i) (f 1)
      · obtain ⟨x', -, hx'y, hx'1, hx'2⟩ := last_index hc
        obtain ⟨y'', h5, h6, h7, h8⟩ := first_index (p := fun i ↦ G.Adj (q i) (f 3))
          ⟨y₀, hx'y, le_rfl, hy₀⟩
        have a1 : ∀ i, x' ≤ i → i ≤ y'' → (G.Adj (q i) (f 1) ↔ i = x') := fun i h h' ↦
          ⟨fun a ↦ by by_contra hc; exact hx'2 i (by omega) (by omega) a,
            by rintro rfl; exact hx'1⟩
        have a2 : ∀ i, x' ≤ i → i ≤ y'' → (G.Adj (q i) (f 3) ↔ i = y'') := fun i h h' ↦
          ⟨fun a ↦ by by_contra hc; exact h8 i (by omega) (by omega) a, by rintro rfl; exact h7⟩
        exact F.no_two_segments hG hq hz 1 3 x' y'' x y (by omega) (by omega) (by omega) h5
          (by omega) hxy hym a1 a2
          (.inl fun i h h' ↦ ⟨hS1 i h h', hS3 i h h'⟩)
      · push Not at hc
        have := F.even_near hG hq hz 2 1 0 x₀ (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun i _ hi ↦ h2 i (by omega)) (fun i _ hi ↦
            ⟨fun a ↦ by
              by_contra hne
              by_cases hiy : i ≤ y₀
              · exact hc i (by omega) hiy a
              · exact hx₀' i (by omega) (by omega) a, by rintro rfl; exact hx₀⟩)
        omega
    · push Not at hb
      have := F.even_near hG hq hz 2 3 0 y (by omega) (by omega) (by omega) (by omega) hym
        (fun i _ hi ↦ h2 i (by omega)) (fun i _ hi ↦
          ⟨fun a ↦ by
            by_contra hne
            by_cases hix : i ≤ x
            · exact hb i (by omega) hix a
            · exact hy' i (by omega) (by omega) a, by rintro rfl; exact hy⟩)
      omega
  refine ⟨first, fun h i hi h' ↦ ?_⟩
  obtain ⟨y, -, hym, hy, hy'⟩ := first_index (p := fun i ↦ G.Adj (q i) (f 3)) ⟨i, i.zero_le, hi, h'⟩
  have h3 : ∀ i, 0 ≤ i → i ≤ y → (G.Adj (q i) (f 3) ↔ i = y) := fun i h h' ↦
    ⟨fun a ↦ by by_contra hc; exact hy' i h (by omega) a, by rintro rfl; exact hy⟩
  have e1 := F.odd_far hG hq hz 1 3 0 y (by omega) (by omega) (by omega) (by omega) hym
    (fun i _ hi ↦ ⟨fun a ↦ by by_contra hc; exact first i (by omega) (by omega) a,
      by rintro rfl; exact h⟩) h3
  have e2 := F.even_near hG hq hz 2 3 0 y (by omega) (by omega) (by omega) (by omega) hym
    (fun i _ hi ↦ h2 i (by omega)) h3
  omega

end IsFivePath

end SimpleGraph
