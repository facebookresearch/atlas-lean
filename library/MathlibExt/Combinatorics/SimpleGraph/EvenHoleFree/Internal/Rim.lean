/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.EvenHoleFree.Internal.InducedPath
import Mathlib.Tactic.IntervalCases

/-!
# Holes in the neighbourhood of a vertex

In an even-hole-free graph, the vertices of a hole in the neighbourhood of `z` do not all have
neighbours in a connected set apart from `z` (`IsRim.false_of_attached`).
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/- `f` runs periodically along an induced cycle of odd length `n ≥ 5` in the neighbourhood of
`z`. -/
structure IsRim (G : SimpleGraph V) (z : V) (n : ℕ) (f : ℕ → V) : Prop where
  five : 5 ≤ n
  odd : Odd n
  per : ∀ t, f (t + n) = f t
  ne : ∀ s t, s < t → t < s + n → f s ≠ f t
  adj : ∀ s t, s < t → t < s + n → (G.Adj (f s) (f t) ↔ t = s + 1 ∨ t + 1 = s + n)
  hub : ∀ t, G.Adj z (f t)

/-- `w` sees exactly the vertex `f a` of the cycle. -/
private def RimSees₁ (G : SimpleGraph V) (n : ℕ) (f : ℕ → V) (a : ℕ) (w : V) : Prop :=
  ∀ t, a ≤ t → t < a + n → (G.Adj w (f t) ↔ t = a)

/-- `w` sees exactly the vertices `f a` and `f (a + 1)` of the cycle. -/
private def RimSees₂ (G : SimpleGraph V) (n : ℕ) (f : ℕ → V) (a : ℕ) (w : V) : Prop :=
  ∀ t, a ≤ t → t < a + n → (G.Adj w (f t) ↔ t = a ∨ t = a + 1)

/-- The vertices `w` and `w'` do not see two single vertices of the cycle which are distinct and not
consecutive; `w` does not see a single vertex `f a` when `w'` sees a pair starting at `f (a + t)`
with `t` odd and `t + 2 ≤ n`; and `w` and `w'` do not see two different pairs. -/
private def RimGood (G : SimpleGraph V) (n : ℕ) (f : ℕ → V) (w w' : V) : Prop :=
  (∀ a b, G.RimSees₁ n f a w → G.RimSees₁ n f b w' → a + 2 ≤ b → b + 2 ≤ a + n → False) ∧
  (∀ a t, G.RimSees₁ n f a w → G.RimSees₂ n f (a + t) w' → t % 2 = 1 → t + 2 ≤ n → False) ∧
  (∀ i k, G.RimSees₂ n f i w → G.RimSees₂ n f k w' → i < k → k < i + n → False)

/-- Offsets from the first pair at which an inner vertex of a path joining two pairs, at offset `κ`,
can see a single vertex. -/
private def RimMark (κ δ : ℕ) : Prop :=
  (κ % 2 = 1 → 1 ≤ δ ∧ δ ≤ κ ∧ δ % 2 = 1) ∧ (κ % 2 = 0 → δ = 0 ∨ κ + 1 ≤ δ ∧ δ % 2 = 1)

private theorem mark_of {n i k d : ℕ} (hn : n % 2 = 1) (h1 : i < k) (h2 : k < i + n) (hd1 : i ≤ d)
    (hd2 : d < i + n) (c1 : ¬ ((i + n - d) % 2 = 1 ∧ i + n - d + 2 ≤ n))
    (c2 : d ≤ k → ¬ ((k - d) % 2 = 1 ∧ k - d + 2 ≤ n))
    (c3 : k < d → ¬ ((k + n - d) % 2 = 1 ∧ k + n - d + 2 ≤ n)) : RimMark (k - i) (d - i) := by
  obtain ⟨κ, rfl⟩ : ∃ κ, k = i + κ := ⟨k - i, by omega⟩
  obtain ⟨δ, rfl⟩ : ∃ δ, d = i + δ := ⟨d - i, by omega⟩
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  by_cases h3 : δ ≤ κ
  · have c2 := c2 (by omega)
    clear c3
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> omega
  · have c3 := c3 (by omega)
    clear c2
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> omega

private theorem RimMark.unique {n κ δ δ' : ℕ} (hn : n % 2 = 1) (h1 : 1 ≤ κ) (h2 : κ < n)
    (hδ : δ < n) (hδ' : δ' < n) (h : RimMark κ δ) (h' : RimMark κ δ')
    (e : ¬ (δ + 2 ≤ δ' ∧ δ' + 2 ≤ δ + n)) (e' : ¬ (δ' + 2 ≤ δ ∧ δ + 2 ≤ δ' + n)) : δ = δ' := by
  rcases Nat.mod_two_eq_zero_or_one κ with hκ | hκ
  · have a := h.2 hκ
    have a' := h'.2 hκ
    omega
  · have a := h.1 hκ
    have a' := h'.1 hκ
    omega

namespace IsRim

variable {z : V} {n : ℕ} {f : ℕ → V} (R : G.IsRim z n f)

include R

private theorem win₁ {a d t : ℕ} {w : V} (h : G.RimSees₁ n f d w) (h1 : a ≤ d) (h2 : d < a + n)
    (h3 : a ≤ t) (h4 : t ≤ a + n) : G.Adj w (f t) ↔ t = d ∨ t = d + n := by
  have h5 := R.five
  by_cases hd : d ≤ t
  · by_cases ht : t < d + n
    · rw [h t hd ht]; omega
    · obtain rfl : t = d + n := by omega
      rw [R.per, h d le_rfl (by omega)]; omega
  · rw [← R.per, h (t + n) (by omega) (by omega)]; omega

private theorem win₂ {a d t : ℕ} {w : V} (h : G.RimSees₂ n f d w) (h1 : a ≤ d) (h2 : d < a + n)
    (h3 : a ≤ t) (h4 : t ≤ a + n) :
    G.Adj w (f t) ↔ t = d ∨ t = d + 1 ∨ t = d + n ∨ t + n = d + 1 := by
  have h5 := R.five
  by_cases hd : d ≤ t
  · by_cases ht : t < d + n
    · rw [h t hd ht]; omega
    · obtain rfl : t = d + n := by omega
      rw [R.per, h d le_rfl (by omega)]; omega
  · rw [← R.per, h (t + n) (by omega) (by omega)]; omega

private theorem up₂ {d : ℕ} {w : V} (h : G.RimSees₂ n f d w) : G.RimSees₂ n f (d + n) w := by
  intro t h1 h2
  obtain ⟨s, rfl⟩ : ∃ s, t = s + n := ⟨t - n, by omega⟩
  rw [R.per, h s (by omega) (by omega)]; omega

/-- Every vertex of the cycle has an index in a given window. -/
private theorem rep (x t : ℕ) : ∃ d, x ≤ d ∧ d < x + n ∧ f d = f t := by
  have h5 := R.five
  have hper : ∀ k t, f (t + n * k) = f t := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => intro t; rw [Nat.mul_succ, ← Nat.add_assoc, R.per, ih]
  have hmod : ∀ t, f (t % n) = f t := by
    intro t
    conv_rhs => rw [← Nat.mod_add_div t n, hper]
  have h1 := Nat.mod_lt t (show 0 < n by omega)
  have h2 := Nat.mod_lt x (show 0 < n by omega)
  have h3 := Nat.mod_add_div x n
  by_cases hle : x % n ≤ t % n
  · refine ⟨t % n + n * (x / n), by omega, by omega, ?_⟩
    rw [hper, hmod]
  · refine ⟨t % n + n * (x / n) + n, by omega, by omega, ?_⟩
    rw [R.per, hper, hmod]

/-- A vertex apart from `z` sees nothing, one vertex, or two consecutive vertices of the cycle. -/
private theorem classify (hG : G.EvenHoleFree) {w : V} (hw : w ≠ z ∧ ¬ G.Adj z w) (x : ℕ) :
    (∀ t, ¬ G.Adj w (f t)) ∨ (∃ d, x ≤ d ∧ d < x + n ∧ G.RimSees₁ n f d w) ∨
      ∃ d, x ≤ d ∧ d < x + n ∧ G.RimSees₂ n f d w := by
  have h5 := R.five
  have hsq : ∀ s t, s < t → t < s + n → G.Adj w (f s) → G.Adj w (f t) →
      t = s + 1 ∨ t + 1 = s + n := by
    intro s t h1 h2 h3 h4
    rw [← R.adj s t h1 h2]
    exact (hG.not_square h3 (R.hub s).symm (R.hub t) h4.symm hw.1 (R.ne s t h1 h2)).resolve_left
      fun h ↦ hw.2 h.symm
  by_cases h0 : ∃ t, G.Adj w (f t)
  · refine .inr ?_
    -- a representative in the window
    obtain ⟨d, hd1, hd2, hd3⟩ : ∃ d, x ≤ d ∧ d < x + n ∧ G.Adj w (f d) := by
      obtain ⟨t, ht⟩ := h0
      obtain ⟨d, h1, h2, h3⟩ := R.rep x t
      exact ⟨d, h1, h2, h3 ▸ ht⟩
    by_cases h1 : G.Adj w (f (d + 1))
    · refine .inr ⟨d, hd1, hd2, fun t ht1 ht2 ↦ ⟨fun h ↦ ?_, ?_⟩⟩
      · by_contra hc
        have e1 := hsq d t (by omega) (by omega) hd3 h
        have e2 := hsq (d + 1) t (by omega) (by omega) h1 h
        omega
      · rintro (rfl | rfl)
        exacts [hd3, h1]
    · by_cases h2 : G.Adj w (f (d + n - 1))
      · -- the pair `d - 1, d`
        have key : ∀ e, e + 1 = d ∨ e + 1 = d + n → G.RimSees₂ n f e w := by
          intro e he t ht1 ht2
          have he0 : G.Adj w (f e) := by
            rcases he with he | he
            · rw [← R.per, show e + n = d + n - 1 by omega]; exact h2
            · rw [show e = d + n - 1 by omega]; exact h2
          have he1 : G.Adj w (f (e + 1)) := by
            rcases he with he | he
            · rw [he]; exact hd3
            · rw [he, R.per]; exact hd3
          constructor
          · intro h
            by_contra hc
            have e1 := hsq e t (by omega) (by omega) he0 h
            have e2 := hsq (e + 1) t (by omega) (by omega) he1 h
            omega
          · rintro (rfl | rfl)
            exacts [he0, he1]
        by_cases hx : x = d
        · exact .inr ⟨d + n - 1, by omega, by omega, key _ (by omega)⟩
        · exact .inr ⟨d - 1, by omega, by omega, key _ (by omega)⟩
      · refine .inl ⟨d, hd1, hd2, fun t ht1 ht2 ↦ ⟨fun h ↦ ?_, ?_⟩⟩
        · by_contra hc
          rcases hsq d t (by omega) (by omega) hd3 h with rfl | e
          · exact h1 h
          · rw [show t = d + n - 1 by omega] at h; exact h2 h
        · rintro rfl; exact hd3
  · push Not at h0
    exact .inl h0

/-- An arc of the cycle is an induced path. -/
private theorem arc (x : ℕ) {l : ℕ} (hl : l + 2 ≤ n) : G.IsIndPath (fun t ↦ f (x + t)) l := by
  intro i j hij hj
  refine ⟨R.ne _ _ (by omega) (by omega), ?_⟩
  rw [R.adj _ _ (by omega) (by omega)]
  omega

variable {q : ℕ → V} {m : ℕ}

/-- An induced path apart from `z`, on which only the first vertex is adjacent to `f x` and only the
last one to `f y`, has odd length if `f x` and `f y` are distinct and not consecutive on the
cycle. -/
private theorem odd_hub (hG : G.EvenHoleFree) (hq : G.IsIndPath q m)
    (hz : ∀ i ≤ m, q i ≠ z ∧ ¬ G.Adj z (q i)) {x y : ℕ} (h1 : x + 2 ≤ y) (h2 : y + 2 ≤ x + n)
    (hx : ∀ i ≤ m, G.Adj (q i) (f x) ↔ i = 0) (hy : ∀ i ≤ m, G.Adj (q i) (f y) ↔ i = m) :
    Odd m := by
  have hne : ∀ i ≤ m, ∀ t, q i ≠ f t := by
    intro i hi t h
    exact (hz i hi).2 (h ▸ R.hub t)
  have hxy : f x ≠ f y ∧ ¬ G.Adj (f x) (f y) :=
    ⟨R.ne x y (by omega) (by omega), by rw [R.adj x y (by omega) (by omega)]; omega⟩
  have hp : G.IsIndPath (fun j ↦ if j = 0 then f y else if j = 1 then z else f x) 2 := by
    intro i j hij hj
    interval_cases j <;> interval_cases i
    · simpa using ⟨(R.hub y).ne.symm, (R.hub y).symm⟩
    · simpa using ⟨hxy.1.symm, fun h ↦ hxy.2 h.symm⟩
    · simpa using ⟨(R.hub x).ne, R.hub x⟩
  have := hG.odd_add hq hp (by omega) (by
    intro i hi j hj
    interval_cases j
    · simpa using hne i hi y
    · simpa using (hz i hi).1
    · simpa using hne i hi x) (by
    intro i hi j hj
    interval_cases j
    · simpa using hy i hi
    · simpa using fun h ↦ (hz i hi).2 h.symm
    · simpa using hx i hi)
  rw [Nat.odd_iff] at this ⊢
  omega

/-- The lengths of an arc `f x, …, f (x + l)` of the cycle and of an induced path apart from `z`,
joined by exactly two edges, from the last vertex of the path to `f x` and from the first one to
`f (x + l)`, have an odd sum. -/
private theorem odd_arc (hG : G.EvenHoleFree) (hq : G.IsIndPath q m)
    (hz : ∀ i ≤ m, q i ≠ z ∧ ¬ G.Adj z (q i)) (hm : 1 ≤ m) {x l : ℕ} (hl : l + 2 ≤ n)
    (h : ∀ i ≤ m, ∀ t ≤ l, G.Adj (q i) (f (x + t)) ↔ (i = m ∧ t = 0) ∨ (i = 0 ∧ t = l)) :
    Odd (m + l) := by
  by_cases h1 : m + l = 1
  · rw [h1]; exact odd_one
  exact hG.odd_add hq (R.arc x hl) (by omega)
    (fun i hi j _ h' ↦ (hz i hi).2 (h' ▸ R.hub (x + j))) h

/-- The same as `odd_arc` for a path running in the other direction. -/
private theorem odd_arc' (hG : G.EvenHoleFree) (hq : G.IsIndPath q m)
    (hz : ∀ i ≤ m, q i ≠ z ∧ ¬ G.Adj z (q i)) (hm : 1 ≤ m) {x l : ℕ} (hl : l + 2 ≤ n)
    (h : ∀ i ≤ m, ∀ t ≤ l, G.Adj (q i) (f (x + t)) ↔ (i = 0 ∧ t = 0) ∨ (i = m ∧ t = l)) :
    Odd (m + l) :=
  R.odd_arc hG hq.reverse (fun i _ ↦ hz (m - i) (by omega)) hm hl (fun i hi t ht ↦ by
    rw [h (m - i) (by omega) t ht]; omega)

/-- A vertex does not see exactly one and exactly two vertices. -/
private theorem not_both {a b : ℕ} {w : V} (h₁ : G.RimSees₁ n f a w) (h₂ : G.RimSees₂ n f b w) :
    False := by
  have h5 := R.five
  obtain ⟨d, h1, h2, h3⟩ := R.rep a b
  obtain ⟨e, h4, h6, h7⟩ := R.rep a (b + 1)
  have e1 := (h₁ d h1 h2).1 (h3 ▸ (h₂ b le_rfl (by omega)).2 (.inl rfl))
  have e2 := (h₁ e h4 h6).1 (h7 ▸ (h₂ (b + 1) (by omega) (by omega)).2 (.inr rfl))
  exact R.ne b (b + 1) (by omega) (by omega) (by rw [← h3, ← h7, e1, e2])

private theorem rep₂ (hG : G.EvenHoleFree) {a : ℕ} {w : V} (hw : w ≠ z ∧ ¬ G.Adj z w)
    (h : G.RimSees₂ n f a w) (x : ℕ) : ∃ d, x ≤ d ∧ d < x + n ∧ G.RimSees₂ n f d w := by
  have h5 := R.five
  rcases R.classify hG hw x with h' | ⟨d, -, -, h'⟩ | h'
  · exact absurd ((h a le_rfl (by omega)).2 (.inl rfl)) (h' a)
  · exact (R.not_both h' h).elim
  · exact h'

/-- A form of `odd_hub` in which `P₀`, `Pₘ` and `Pᵢ` describe what the first, the last and the inner
vertices of the path see in the window from `a` to `a + n`. -/
private theorem hub_of (hG : G.EvenHoleFree) (hq : G.IsIndPath q m)
    (hz : ∀ i ≤ m, q i ≠ z ∧ ¬ G.Adj z (q i)) (hm : 1 ≤ m) {a : ℕ} {P₀ Pₘ Pᵢ : ℕ → Prop}
    (S₀ : ∀ t, a ≤ t → t ≤ a + n → (G.Adj (q 0) (f t) ↔ P₀ t))
    (Sₘ : ∀ t, a ≤ t → t ≤ a + n → (G.Adj (q m) (f t) ↔ Pₘ t))
    (Sᵢ : ∀ i, 0 < i → i < m → ∀ t, a ≤ t → t ≤ a + n → G.Adj (q i) (f t) → Pᵢ t)
    (x y : ℕ) (h1 : x + 2 ≤ y) (h2 : y + 2 ≤ x + n) (hx : a ≤ x) (hy : y ≤ a + n)
    (x₀ : P₀ x) (xₘ : ¬ Pₘ x) (xᵢ : ¬ Pᵢ x) (y₀ : ¬ P₀ y) (yₘ : Pₘ y) (yᵢ : ¬ Pᵢ y) : Odd m := by
  refine R.odd_hub hG hq hz h1 h2 (fun i hi ↦ ?_) (fun i hi ↦ ?_)
  · rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simpa using (S₀ x hx (by omega)).2 x₀
    · rcases hi.lt_or_eq with hi1 | rfl
      · exact ⟨fun h ↦ (xᵢ (Sᵢ i hi0 hi1 x hx (by omega) h)).elim, fun h ↦ by omega⟩
      · exact ⟨fun h ↦ (xₘ ((Sₘ x hx (by omega)).1 h)).elim, fun h ↦ by omega⟩
  · rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact ⟨fun h ↦ (y₀ ((S₀ y (by omega) hy).1 h)).elim, fun h ↦ by omega⟩
    · rcases hi.lt_or_eq with hi1 | rfl
      · exact ⟨fun h ↦ (yᵢ (Sᵢ i hi0 hi1 y (by omega) hy h)).elim, fun h ↦ by omega⟩
      · simpa using (Sₘ y (by omega) hy).2 yₘ

/-- A form of `odd_arc` and `odd_arc'` in which `P₀`, `Pₘ` and `Pᵢ` describe what the first, the
last and the inner vertices of the path see in the window from `a` to `a + n`. -/
private theorem arc_of (hG : G.EvenHoleFree) (hq : G.IsIndPath q m)
    (hz : ∀ i ≤ m, q i ≠ z ∧ ¬ G.Adj z (q i)) (hm : 1 ≤ m) {a : ℕ} {P₀ Pₘ Pᵢ : ℕ → Prop}
    (S₀ : ∀ t, a ≤ t → t ≤ a + n → (G.Adj (q 0) (f t) ↔ P₀ t))
    (Sₘ : ∀ t, a ≤ t → t ≤ a + n → (G.Adj (q m) (f t) ↔ Pₘ t))
    (Sᵢ : ∀ i, 0 < i → i < m → ∀ t, a ≤ t → t ≤ a + n → G.Adj (q i) (f t) → Pᵢ t)
    (u l u₀ u₁ : ℕ) (hu : a ≤ u) (hul : u + l ≤ a + n) (hl : l + 2 ≤ n)
    (hdir : (u₀ = u ∧ u₁ = u + l) ∨ (u₀ = u + l ∧ u₁ = u))
    (h₀ : ∀ t, u ≤ t → t ≤ u + l → (P₀ t ↔ t = u₀)) (hₘ : ∀ t, u ≤ t → t ≤ u + l → (Pₘ t ↔ t = u₁))
    (hᵢ : ∀ t, u ≤ t → t ≤ u + l → ¬ Pᵢ t) : Odd (m + l) := by
  have key : ∀ i ≤ m, ∀ t ≤ l, G.Adj (q i) (f (u + t)) ↔
      (i = 0 ∧ u + t = u₀) ∨ (i = m ∧ u + t = u₁) := by
    intro i hi t ht
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [S₀ _ (by omega) (by omega), h₀ _ (by omega) (by omega)]; omega
    · rcases hi.lt_or_eq with hi1 | rfl
      · exact ⟨fun h ↦ (hᵢ _ (by omega) (by omega) (Sᵢ i hi0 hi1 _ (by omega) (by omega) h)).elim,
          fun h ↦ by omega⟩
      · rw [Sₘ _ (by omega) (by omega), hₘ _ (by omega) (by omega)]; omega
  rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact R.odd_arc' hG hq hz hm hl fun i hi t ht ↦ by rw [key i hi t ht]; omega
  · exact R.odd_arc hG hq hz hm hl fun i hi t ht ↦ by rw [key i hi t ht]; omega

/-- There is no induced path apart from `z` which joins two different pairs of the cycle and whose
inner vertices see at most the vertex `f D` of the cycle, for an offset as in `RimMark`. -/
private theorem false_of_two (hG : G.EvenHoleFree) (hq : G.IsIndPath q m)
    (hz : ∀ i ≤ m, q i ≠ z ∧ ¬ G.Adj z (q i)) (hm : 1 ≤ m) {i k D : ℕ} (h1 : i < k) (h2 : k < i + n)
    (S₀ : ∀ t, i ≤ t → t ≤ i + n → (G.Adj (q 0) (f t) ↔ t = i ∨ t = i + 1 ∨ t = i + n))
    (Sₘ : ∀ t, i ≤ t → t ≤ i + n → (G.Adj (q m) (f t) ↔ t = k ∨ t = k + 1 ∨ t + n = k + 1))
    (Sᵢ : ∀ j, 0 < j → j < m → ∀ t, i ≤ t → t ≤ i + n → G.Adj (q j) (f t) → t = D ∨ t = D + n)
    (hD1 : i ≤ D) (hD2 : D < i + n) (hDn : RimMark (k - i) (D - i)) : False := by
  have h5 := R.five
  have hodd := Nat.odd_iff.1 R.odd
  obtain ⟨κ, rfl⟩ : ∃ κ, k = i + κ := ⟨k - i, by omega⟩
  obtain ⟨δ, rfl⟩ : ∃ δ, D = i + δ := ⟨D - i, by omega⟩
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at hDn
  obtain ⟨c1, c2⟩ := hDn
  by_cases hp : κ % 2 = 1
  · have hδ := c1 hp
    have hκ : κ + 2 ≤ n := by omega
    clear c1 c2
    have o2 := R.arc_of hG hq hz hm S₀ Sₘ Sᵢ (i + κ + 1) (n - κ - 1) (i + n) (i + κ + 1)
      (by omega) (by omega) (by omega) (by omega) (fun t _ _ ↦ by omega)
      (fun t _ _ ↦ by omega) (fun t _ _ ↦ by omega)
    have o1 : Odd m := by
      by_cases h4 : δ = κ
      · by_cases h6 : κ + 3 ≤ n
        · exact R.hub_of hG hq hz hm S₀ Sₘ Sᵢ i (i + κ + 1) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact R.hub_of hG hq hz hm S₀ Sₘ Sᵢ (i + 1) (i + κ + 1) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact R.hub_of hG hq hz hm S₀ Sₘ Sᵢ i (i + κ) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [Nat.odd_iff] at o1 o2; omega
  · have hδ := c2 (by omega)
    clear c1 c2
    have o2 := R.arc_of hG hq hz hm S₀ Sₘ Sᵢ (i + 1) (κ - 1) (i + 1) (i + κ)
      (by omega) (by omega) (by omega) (by omega) (fun t _ _ ↦ by omega)
      (fun t _ _ ↦ by omega) (fun t _ _ ↦ by omega)
    have o1 : Odd m := by
      by_cases h3 : κ = 2
      · by_cases h4 : δ = 3
        · exact R.hub_of hG hq hz hm S₀ Sₘ Sᵢ i (i + κ) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact R.hub_of hG hq hz hm S₀ Sₘ Sᵢ (i + 1) (i + κ + 1) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact R.hub_of hG hq hz hm S₀ Sₘ Sᵢ (i + 1) (i + κ) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [Nat.odd_iff] at o1 o2; omega

/-- Two inner vertices of a shortest bad path see equal or neighbouring vertices. -/
private theorem two (H : ∀ s s', s < s' → s' ≤ m → s' - s < m →
      G.RimGood n f (q s) (q s') ∧ G.RimGood n f (q s') (q s)) :
    ∀ s s' d d', 0 < s → s < m → 0 < s' → s' < m → G.RimSees₁ n f d (q s) →
      G.RimSees₁ n f d' (q s') → ¬ (d + 2 ≤ d' ∧ d' + 2 ≤ d + n) := by
  have h5 := R.five
  rintro s s' d d' h1 h2 h3 h4 h h' ⟨h6, h7⟩
  rcases lt_trichotomy s s' with hs | rfl | hs
  · exact (H s s' hs h4.le (by omega)).1.1 d d' h h' h6 h7
  · have := (h' d' le_rfl (by omega)).2 rfl
    rw [h d' (by omega) (by omega)] at this
    omega
  · exact (H s' s hs h2.le (by omega)).2.1 d d' h h' h6 h7

private theorem good₁ (hG : G.EvenHoleFree) (hq : G.IsIndPath q m)
    (hz : ∀ i ≤ m, q i ≠ z ∧ ¬ G.Adj z (q i)) (hm : 1 ≤ m)
    (H : ∀ s s', s < s' → s' ≤ m → s' - s < m → G.RimGood n f (q s) (q s') ∧
      G.RimGood n f (q s') (q s))
    (cl : ∀ a s, 0 < s → s < m → (∀ t, ¬ G.Adj (q s) (f t)) ∨
      ∃ d, a ≤ d ∧ d < a + n ∧ G.RimSees₁ n f d (q s))
    (a b : ℕ) (ha : G.RimSees₁ n f a (q 0)) (hb : G.RimSees₁ n f b (q m)) (h1 : a + 2 ≤ b)
    (h2 : b + 2 ≤ a + n) : False := by
  have h5 := R.five
  have hodd := Nat.odd_iff.1 R.odd
  have S₀ : ∀ t, a ≤ t → t ≤ a + n → (G.Adj (q 0) (f t) ↔ t = a ∨ t = a + n) :=
    fun t h3 h4 ↦ R.win₁ ha le_rfl (by omega) h3 h4
  have Sₘ : ∀ t, a ≤ t → t ≤ a + n → (G.Adj (q m) (f t) ↔ t = b) := fun t h3 h4 ↦ by
    rw [R.win₁ hb (by omega) (by omega) h3 h4]; omega
  have Sᵢ : ∀ i, 0 < i → i < m → ∀ t, a ≤ t → t ≤ a + n → G.Adj (q i) (f t) →
      (t = a + 1 ∧ b = a + 2) ∨ (t + 1 = a + n ∧ b + 2 = a + n) := by
    intro s hs1 hs2 t h3 h4 h
    rcases cl a s hs1 hs2 with h' | ⟨d, hd1, hd2, hd⟩
    · exact (h' t h).elim
    rw [R.win₁ hd hd1 hd2 h3 h4] at h
    have e1 : ¬ (a + 2 ≤ d ∧ d + 2 ≤ a + n) := fun h ↦
      (H 0 s hs1 hs2.le (by omega)).1.1 a d ha hd h.1 h.2
    have e2 : ¬ (d + 2 ≤ b ∧ b + 2 ≤ d + n) := fun h ↦
      (H s m hs2 le_rfl (by omega)).1.1 d b hd hb h.1 h.2
    have e3 : ¬ (b + 2 ≤ d ∧ d + 2 ≤ b + n) := fun h ↦
      (H s m hs2 le_rfl (by omega)).2.1 b d hb hd h.1 h.2
    omega
  have o1 := R.hub_of hG hq hz hm S₀ Sₘ Sᵢ a b h1 h2 le_rfl (by omega) (by omega) (by omega)
    (by omega) (by omega) rfl (by omega)
  rw [Nat.odd_iff] at o1
  by_cases hp : (b - a) % 2 = 1
  · have o2 := R.arc_of hG hq hz hm S₀ Sₘ Sᵢ a (b - a) a b le_rfl (by omega) (by omega)
      (by omega) (fun t _ _ ↦ by omega) (fun t _ _ ↦ by omega) (fun t _ _ ↦ by omega)
    rw [Nat.odd_iff] at o2; omega
  · have o2 := R.arc_of hG hq hz hm S₀ Sₘ Sᵢ b (a + n - b) (a + n) b (by omega) (by omega)
      (by omega) (by omega) (fun t _ _ ↦ by omega) (fun t _ _ ↦ by omega) (fun t _ _ ↦ by omega)
    rw [Nat.odd_iff] at o2; omega

private theorem good₂ (hG : G.EvenHoleFree) (hq : G.IsIndPath q m)
    (hz : ∀ i ≤ m, q i ≠ z ∧ ¬ G.Adj z (q i)) (hm : 1 ≤ m)
    (H : ∀ s s', s < s' → s' ≤ m → s' - s < m → G.RimGood n f (q s) (q s') ∧
      G.RimGood n f (q s') (q s))
    (cl : ∀ a s, 0 < s → s < m → (∀ t, ¬ G.Adj (q s) (f t)) ∨
      ∃ d, a ≤ d ∧ d < a + n ∧ G.RimSees₁ n f d (q s))
    (a τ : ℕ) (ha : G.RimSees₁ n f a (q 0)) (hb : G.RimSees₂ n f (a + τ) (q m)) (hτ : τ % 2 = 1)
    (h2 : τ + 2 ≤ n) : False := by
  have h5 := R.five
  have hodd := Nat.odd_iff.1 R.odd
  have S₀ : ∀ t, a ≤ t → t ≤ a + n → (G.Adj (q 0) (f t) ↔ t = a ∨ t = a + n) :=
    fun t h3 h4 ↦ R.win₁ ha le_rfl (by omega) h3 h4
  have Sₘ : ∀ t, a ≤ t → t ≤ a + n → (G.Adj (q m) (f t) ↔ t = a + τ ∨ t = a + τ + 1) :=
    fun t h3 h4 ↦ by rw [R.win₂ hb (by omega) (by omega) h3 h4]; omega
  have near : ∀ s d, 0 < s → s < m → a ≤ d → d < a + n → G.RimSees₁ n f d (q s) →
      d = a + 1 ∨ d + 1 = a + n := by
    intro s d hs1 hs2 hd1 hd2 hd
    have e1 : ¬ (a + 2 ≤ d ∧ d + 2 ≤ a + n) := fun h ↦
      (H 0 s hs1 hs2.le (by omega)).1.1 a d ha hd h.1 h.2
    have e2 : d ≠ a := by
      rintro rfl
      exact (H s m hs2 le_rfl (by omega)).1.2.1 d τ hd hb hτ h2
    omega
  obtain ⟨D, hD', Sᵢ⟩ : ∃ D, (D = a + 1 ∨ D + 1 = a + n) ∧ ∀ i, 0 < i → i < m → ∀ t, a ≤ t →
      t ≤ a + n → G.Adj (q i) (f t) → t = D := by
    by_cases h : ∃ s, 0 < s ∧ s < m ∧ G.RimSees₁ n f (a + 1) (q s)
    · obtain ⟨s, hs1, hs2, hs⟩ := h
      refine ⟨a + 1, .inl rfl, fun i hi1 hi2 t h3 h4 h ↦ ?_⟩
      rcases cl a i hi1 hi2 with h' | ⟨d, hd1, hd2, hd⟩
      · exact (h' t h).elim
      rw [R.win₁ hd hd1 hd2 h3 h4] at h
      have e1 := near i d hi1 hi2 hd1 hd2 hd
      have e2 := R.two H s i _ _ hs1 hs2 hi1 hi2 hs hd
      omega
    · refine ⟨a + n - 1, .inr (by omega), fun i hi1 hi2 t h3 h4 h' ↦ ?_⟩
      rcases cl a i hi1 hi2 with h'' | ⟨d, hd1, hd2, hd⟩
      · exact (h'' t h').elim
      rw [R.win₁ hd hd1 hd2 h3 h4] at h'
      have e1 := near i d hi1 hi2 hd1 hd2 hd
      have e2 : d ≠ a + 1 := by rintro rfl; exact h ⟨i, hi1, hi2, hd⟩
      omega
  have o1 : Odd m := by
    by_cases h1 : τ = 1
    · exact R.hub_of hG hq hz hm S₀ Sₘ Sᵢ a (a + 2) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact R.hub_of hG hq hz hm S₀ Sₘ Sᵢ a (a + τ) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [Nat.odd_iff] at o1
  rcases hD' with hD' | hD'
  · have o2 := R.arc_of hG hq hz hm S₀ Sₘ Sᵢ (a + τ + 1) (n - τ - 1) (a + n) (a + τ + 1)
      (by omega) (by omega) (by omega) (by omega) (fun t _ _ ↦ by omega) (fun t _ _ ↦ by omega)
      (fun t _ _ ↦ by omega)
    rw [Nat.odd_iff] at o2; omega
  · have o2 := R.arc_of hG hq hz hm S₀ Sₘ Sᵢ a τ a (a + τ)
      (by omega) (by omega) (by omega) (by omega) (fun t _ _ ↦ by omega) (fun t _ _ ↦ by omega)
      (fun t _ _ ↦ by omega)
    rw [Nat.odd_iff] at o2; omega

private theorem good₃ (hG : G.EvenHoleFree) (hq : G.IsIndPath q m)
    (hz : ∀ i ≤ m, q i ≠ z ∧ ¬ G.Adj z (q i)) (hm : 1 ≤ m)
    (H : ∀ s s', s < s' → s' ≤ m → s' - s < m → G.RimGood n f (q s) (q s') ∧
      G.RimGood n f (q s') (q s))
    (cl : ∀ a s, 0 < s → s < m → (∀ t, ¬ G.Adj (q s) (f t)) ∨
      ∃ d, a ≤ d ∧ d < a + n ∧ G.RimSees₁ n f d (q s))
    (i k : ℕ) (hi : G.RimSees₂ n f i (q 0)) (hk : G.RimSees₂ n f k (q m)) (h1 : i < k)
    (h2 : k < i + n) : False := by
  have h5 := R.five
  have hodd := Nat.odd_iff.1 R.odd
  have S₀ : ∀ t, i ≤ t → t ≤ i + n → (G.Adj (q 0) (f t) ↔ t = i ∨ t = i + 1 ∨ t = i + n) :=
    fun t h3 h4 ↦ by rw [R.win₂ hi le_rfl (by omega) h3 h4]; omega
  have Sₘ : ∀ t, i ≤ t → t ≤ i + n →
      (G.Adj (q m) (f t) ↔ t = k ∨ t = k + 1 ∨ t + n = k + 1) :=
    fun t h3 h4 ↦ by rw [R.win₂ hk h1.le h2 h3 h4]; omega
  have near : ∀ s d, 0 < s → s < m → i ≤ d → d < i + n → G.RimSees₁ n f d (q s) →
      RimMark (k - i) (d - i) := by
    intro s d hs1 hs2 hd1 hd2 hd
    have e0 := (H 0 s hs1 hs2.le (by omega)).2.2.1 d
    have e1 := (H s m hs2 le_rfl (by omega)).1.2.1 d
    refine mark_of hodd h1 h2 hd1 hd2 (fun h ↦ e0 (i + n - d) hd ?_ h.1 h.2)
      (fun h' h ↦ e1 (k - d) hd ?_ h.1 h.2) (fun h' h ↦ e1 (k + n - d) hd ?_ h.1 h.2)
    · rw [show d + (i + n - d) = i + n by omega]; exact R.up₂ hi
    · rw [show d + (k - d) = k by omega]; exact hk
    · rw [show d + (k + n - d) = k + n by omega]; exact R.up₂ hk
  by_cases h : ∃ s, 0 < s ∧ s < m ∧ ∃ t, G.Adj (q s) (f t)
  · obtain ⟨s, hs1, hs2, t, ht⟩ := h
    rcases cl i s hs1 hs2 with h' | ⟨D, hD1, hD2, hDs⟩
    · exact (h' t ht).elim
    have hDn := near s D hs1 hs2 hD1 hD2 hDs
    have Sᵢ : ∀ j, 0 < j → j < m → ∀ t, i ≤ t → t ≤ i + n → G.Adj (q j) (f t) →
        t = D ∨ t = D + n := by
      intro j hj1 hj2 t h3 h4 h
      rcases cl i j hj1 hj2 with h' | ⟨d, hd1, hd2, hd⟩
      · exact (h' t h).elim
      rw [R.win₁ hd hd1 hd2 h3 h4] at h
      have e1 := near j d hj1 hj2 hd1 hd2 hd
      have e2 := R.two H s j _ _ hs1 hs2 hj1 hj2 hDs hd
      have e3 := R.two H j s _ _ hj1 hj2 hs1 hs2 hd hDs
      have := RimMark.unique hodd (by omega) (by omega) (by omega) (by omega) e1 hDn (by omega)
        (by omega)
      obtain rfl : d = D := by omega
      exact h
    exact R.false_of_two hG hq hz hm h1 h2 S₀ Sₘ Sᵢ hD1 hD2 hDn
  · push Not at h
    have Sᵢ : ∀ j, 0 < j → j < m → ∀ t, i ≤ t → t ≤ i + n → G.Adj (q j) (f t) → False :=
      fun j hj1 hj2 t _ _ h' ↦ h j hj1 hj2 t h'
    have o1 := R.arc_of hG hq hz hm S₀ Sₘ Sᵢ (k + 1) (i + n - k - 1) (i + n) (k + 1)
      (by omega) (by omega) (by omega) (by omega) (fun t _ _ ↦ by omega)
      (fun t _ _ ↦ by omega) (fun t _ _ ↦ id)
    have o2 := R.arc_of hG hq hz hm S₀ Sₘ Sᵢ (i + 1) (k - i - 1) (i + 1) k
      (by omega) (by omega) (by omega) (by omega) (fun t _ _ ↦ by omega)
      (fun t _ _ ↦ by omega) (fun t _ _ ↦ id)
    rw [Nat.odd_iff] at o1 o2; omega

/-- If no inner vertex of an induced path apart from `z` sees exactly two vertices of the cycle,
then its ends are as in `RimGood`. -/
private theorem good (hG : G.EvenHoleFree) (m : ℕ) : ∀ q : ℕ → V, G.IsIndPath q m →
    (∀ i ≤ m, q i ≠ z ∧ ¬ G.Adj z (q i)) →
    (∀ i, 0 < i → i < m → ∀ a, ¬ G.RimSees₂ n f a (q i)) → G.RimGood n f (q 0) (q m) := by
  have h5 := R.five
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro q hq hz hD
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · refine ⟨fun a b ha hb h1 h2 ↦ ?_, fun a t ha hb _ _ ↦ R.not_both ha hb, fun i k hi hk h1 h2 ↦
        ?_⟩
      · have := (hb b le_rfl (by omega)).2 rfl
        rw [ha b (by omega) (by omega)] at this
        omega
      · have e1 := (hk k le_rfl (by omega)).2 (.inl rfl)
        have e2 := (hk (k + 1) (by omega) (by omega)).2 (.inr rfl)
        rw [hi k (by omega) (by omega)] at e1
        rw [hi (k + 1) (by omega) (by omega)] at e2
        omega
    have H : ∀ s s', s < s' → s' ≤ m → s' - s < m →
        G.RimGood n f (q s) (q s') ∧ G.RimGood n f (q s') (q s) := by
      intro s s' h1 h2 h3
      have a1 := ih (s' - s) h3 (fun i ↦ q (s + i)) (hq.segment (by omega))
        (fun i hi ↦ hz _ (by omega)) (fun i h4 h6 ↦ hD _ (by omega) (by omega))
      have a2 := ih (s' - s) h3 (fun i ↦ q (s + (s' - s - i))) (hq.segment (by omega)).reverse
        (fun i hi ↦ hz _ (by omega)) (fun i h4 h6 ↦ hD _ (by omega) (by omega))
      simp only [Nat.add_zero, Nat.sub_zero, Nat.sub_self, show s + (s' - s) = s' by omega]
        at a1 a2
      exact ⟨a1, a2⟩
    have cl : ∀ a s, 0 < s → s < m → (∀ t, ¬ G.Adj (q s) (f t)) ∨
        ∃ d, a ≤ d ∧ d < a + n ∧ G.RimSees₁ n f d (q s) := by
      intro a s h1 h2
      rcases R.classify hG (hz s h2.le) a with h | h | ⟨d, -, -, h⟩
      · exact .inl h
      · exact .inr h
      · exact (hD s h1 h2 d h).elim
    exact ⟨R.good₁ hG hq hz hm H cl, R.good₂ hG hq hz hm H cl, R.good₃ hG hq hz hm H cl⟩

/-- The two ends of an induced path apart from `z` do not see two different pairs of consecutive
vertices of the cycle. -/
private theorem pairs_eq (hG : G.EvenHoleFree) (m : ℕ) : ∀ q : ℕ → V, G.IsIndPath q m →
    (∀ i ≤ m, q i ≠ z ∧ ¬ G.Adj z (q i)) →
    ∀ i k, G.RimSees₂ n f i (q 0) → G.RimSees₂ n f k (q m) → i < k → k < i + n → False := by
  have h5 := R.five
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro q hq hz i k hi hk h1 h2
    by_cases h : ∃ s, 0 < s ∧ s < m ∧ ∃ a, G.RimSees₂ n f a (q s)
    · obtain ⟨s, hs1, hs2, a, ha⟩ := h
      obtain ⟨l, hl1, hl2, hl⟩ := R.rep₂ hG (hz s hs2.le) ha i
      by_cases hil : l = i
      · subst hil
        refine ih (m - s) (by omega) (fun j ↦ q (s + j)) (hq.segment (by omega))
          (fun j hj ↦ hz _ (by omega)) l k hl ?_ h1 h2
        simpa only [show s + (m - s) = m by omega] using hk
      · exact ih s hs2 q (hq.mono hs2.le) (fun j hj ↦ hz _ (by omega)) i l hi hl (by omega) hl2
    · push Not at h
      exact (R.good hG m q hq hz h).2.2 i k hi hk h1 h2

/- **No hole in the neighbourhood of `z` is completely attached to a connected set apart from
`z`.** -/
theorem false_of_attached (hG : G.EvenHoleFree) {U : Set V}
    (hU : ∀ u ∈ U, ∀ v ∈ U, G.ReachIn U u v) (hzU : ∀ w ∈ U, w ≠ z ∧ ¬ G.Adj z w)
    (hatt : ∀ t, ∃ w ∈ U, G.Adj w (f t)) : False := by
  have h5 := R.five
  have hodd := Nat.odd_iff.1 R.odd
  have path : ∀ w ∈ U, ∀ w' ∈ U, w ≠ w' → ∃ q m, G.IsIndPath q m ∧ q 0 = w ∧ q m = w' ∧
      ∀ i ≤ m, q i ∈ U := by
    intro w hw w' hw' hne
    have nb : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∃ u ∈ U, G.Adj x u := by
      intro x hx y hy hxy
      rcases (hU x hx y hy).cases_head with h | ⟨u, h, -⟩
      · exact absurd h hxy
      · exact ⟨u, h.2, h.1⟩
    obtain ⟨p, k, hp, h0, h1, -, h2⟩ := exists_isIndPath hU hne (nb w hw w' hw' hne)
      (nb w' hw' w hw hne.symm)
    refine ⟨p, k, hp, h0, h1, fun i hi ↦ ?_⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [h0]; exact hw
    · rcases hi.lt_or_eq with hi1 | rfl
      · exact h2 i hi0 hi1
      · rw [h1]; exact hw'
  by_cases hD : ∃ w ∈ U, ∃ a, G.RimSees₂ n f a w
  · obtain ⟨w, hw, a, ha⟩ := hD
    obtain ⟨w', hw', h'⟩ := hatt (a + 2)
    have hne : w' ≠ w := by
      rintro rfl
      have := (ha (a + 2) (by omega) (by omega)).1 h'
      omega
    obtain ⟨q, m, hq, h0, h1, hqU⟩ := path w' hw' w hw hne
    have hz : ∀ i ≤ m, q i ≠ z ∧ ¬ G.Adj z (q i) := fun i hi ↦ hzU _ (hqU i hi)
    -- all pairs on the path are the pair `a`
    have pr : ∀ t ≤ m, ∀ d, a ≤ d → d < a + n → G.RimSees₂ n f d (q t) → d = a := by
      intro t ht d hd1 hd2 hd
      by_contra hda
      refine R.pairs_eq hG (m - t) (fun j ↦ q (t + j)) (hq.segment (by omega))
        (fun j hj ↦ hz _ (by omega)) d (a + n) hd ?_ hd2 (by omega)
      simp only [show t + (m - t) = m by omega, h1]
      exact R.up₂ ha
    have hs : G.RimSees₁ n f (a + 2) (q 0) := by
      rcases R.classify hG (hz 0 (by omega)) a with h | ⟨d, hd1, hd2, hd⟩ | ⟨d, hd1, hd2, hd⟩
      · exact absurd (h0 ▸ h') (h _)
      · have := (R.win₁ hd hd1 hd2 (t := a + 2) (by omega) (by omega)).1 (h0 ▸ h')
        obtain rfl : d = a + 2 := by omega
        exact hd
      · have e1 := (R.win₂ hd hd1 hd2 (t := a + 2) (by omega) (by omega)).1 (h0 ▸ h')
        have e2 := pr 0 (by omega) d hd1 hd2 hd
        omega
    -- the first pair on the path
    have hex : ∃ t, t ≤ m ∧ ∃ d, G.RimSees₂ n f d (q t) := ⟨m, le_rfl, a, by rw [h1]; exact ha⟩
    classical
    obtain ⟨ht, d, hd⟩ := Nat.find_spec hex
    have hmin := fun t (h : t < Nat.find hex) ↦ Nat.find_min hex h
    set t := Nat.find hex
    obtain ⟨e, he1, he2, he⟩ := R.rep₂ hG (hz t ht) hd a
    obtain rfl := pr t ht e he1 he2 he
    refine (R.good hG t q (hq.mono ht) (fun i hi ↦ hz _ (by omega)) fun i _ hi c hc ↦
      hmin i hi ⟨by omega, c, hc⟩).2.1 (e + 2) (n - 2) hs ?_ (by omega) (by omega)
    rw [show e + 2 + (n - 2) = e + n by omega]
    exact R.up₂ he
  · push Not at hD
    obtain ⟨w, hw, h⟩ := hatt 0
    obtain ⟨w', hw', h'⟩ := hatt 2
    have hs : ∀ w ∈ U, ∀ t < n, G.Adj w (f t) → G.RimSees₁ n f t w := by
      intro w hw t ht h
      rcases R.classify hG (hzU w hw) 0 with h' | ⟨d, hd1, hd2, hd⟩ | ⟨d, -, -, hd⟩
      · exact absurd h (h' _)
      · have := (R.win₁ hd hd1 hd2 (t := t) (by omega) (by omega)).1 h
        obtain rfl : d = t := by omega
        exact hd
      · exact (hD w hw d hd).elim
    have s0 := hs w hw 0 (by omega) h
    have s2 := hs w' hw' 2 (by omega) h'
    have hne : w ≠ w' := by
      rintro rfl
      have := (s0 2 (by omega) (by omega)).1 h'
      omega
    obtain ⟨q, m, hq, h0, h1, hqU⟩ := path w hw w' hw' hne
    exact (R.good hG m q hq (fun i hi ↦ hzU _ (hqU i hi)) fun i _ hi c hc ↦
      hD _ (hqU i hi.le) c hc).1 0 2 (h0 ▸ s0) (h1 ▸ s2) (by omega) (by omega)

end IsRim

end SimpleGraph
