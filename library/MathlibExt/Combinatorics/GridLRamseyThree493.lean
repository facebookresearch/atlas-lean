/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.GridLRamsey
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# Monochromatic L-shapes in the three-colored 493 × 493 grid

Every three-coloring of the square of side 493 contains a monochromatic L.

## References

* [I. Mammel, W. Smith and C. Yerger, *Ramsey Theory on the Integer Grid: The “L” Problem*
  (Theorem 6)][mammel2025ramsey]
-/

namespace MetaMathlibExt

open Finset

private abbrev pairs (s : Finset ℕ) := (s ×ˢ s).filter fun p => p.1 < p.2

-- A lower bound for the number of equal-label pairs among m occurrences of g labels.
private def pairBound (g m : ℕ) : ℕ :=
  let k := m / g
  k * m - g * ((k + 1) * k / 2)

private lemma pair_tangent (k n : ℕ) : k * n ≤ n.choose 2 + (k + 1).choose 2 := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.choose_succ_succ n 1, Nat.choose_succ_succ (k + 1) 1]
      simp only [show Nat.succ 1 = 2 by decide, Nat.choose_one_right, Nat.succ_mul, Nat.mul_succ]
      have := ih n
      omega

-- Each slot can carry a set of labels. Count a label once for every pair of slots carrying it.
private def repeats {α : Type*} [DecidableEq α] (s : Finset ℕ) (u : Finset α)
    (f : ℕ → Finset α) : Finset (Σ _ : α, ℕ × ℕ) :=
  u.sigma fun a => pairs (s.filter fun i => a ∈ f i)

private lemma card_le_repeats {α : Type*} [DecidableEq α] (s : Finset ℕ) (u : Finset α)
    (f : ℕ → Finset α) (hf : ∀ i ∈ s, f i ⊆ u) {m : ℕ} (hm : m ≤ ∑ i ∈ s, (f i).card) :
    pairBound u.card m ≤ (repeats s u f).card := by
  let k := m / u.card
  have count : ∑ a ∈ u, (s.filter fun i => a ∈ f i).card = ∑ i ∈ s, (f i).card := by
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    simp only [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr (hf i hi), Nat.cast_id]
  have h := sum_le_sum (s := u) fun a _ => pair_tangent k (s.filter fun i => a ∈ f i).card
  rw [← mul_sum, count, sum_add_distrib, sum_const, Nat.nsmul_eq_mul] at h
  have h' := (Nat.mul_le_mul_left k hm).trans h
  simpa only [pairBound, repeats, card_sigma, card_product_filter_lt, Nat.sub_le_iff_le_add,
    Nat.choose_two_right, Nat.add_one_sub_one, k] using h'

-- Translating [1, 493] to [178, 670] lets partially filled windows use natural indices.
-- The shift 178 is the sum of the two largest slot indices, 59 and 119.
private abbrev Coloring := ℕ × ℕ → Fin 3

private def paint (c : Coloring) (x y : ℕ) := c (x + 1 - 178, y + 1 - 178)

private def Avoids (c : Coloring) : Prop :=
  ∀ {x y u v : ℕ}, 178 ≤ x → 178 ≤ y → x < u → u < 671 → v < 671 → u + y = x + v →
    paint c x y = paint c u y → paint c u y = paint c u v → False

private def slots (x : ℕ) := Ico (178 - x) (min 60 (671 - x))

private lemma slot_bounds {x i : ℕ} (hi : i ∈ slots x) :
    i < 60 ∧ 178 ≤ x + i ∧ x + i < 671 := by
  simp only [slots, mem_Ico, lt_min_iff] at hi
  omega

private abbrev Tag := (Fin 3 × Fin 3) × (ℕ × ℕ)

private def labels : Finset Tag := (univ : Finset (Fin 3)).offDiag ×ˢ pairs (range 60)

private lemma card_labels : labels.card = 10620 := by
  rw [labels, card_product, card_product_filter_lt, card_range, offDiag_card]
  decide

-- A tag records two slots of one diagonal color and the color of their connecting corner.
private def first (c : Coloring) (x : ℕ) : Finset Tag :=
  ((univ ×ˢ univ) ×ˢ pairs (slots x)).filter fun ((r, b), i, k) =>
    paint c (x + i) (x + i) = r ∧ paint c (x + k) (x + k) = r ∧ paint c (x + k) (x + i) = b

private lemma mem_first {c : Coloring} {x i k : ℕ} {r b : Fin 3} :
    ((r, b), i, k) ∈ first c x ↔
      (i ∈ slots x ∧ k ∈ slots x ∧ i < k) ∧ paint c (x + i) (x + i) = r ∧
      paint c (x + k) (x + k) = r ∧ paint c (x + k) (x + i) = b := by
  simp [first, pairs, and_assoc]

private lemma first_subset {c : Coloring} (h : Avoids c) (x : ℕ) : first c x ⊆ labels := by
  rintro ⟨⟨r, b⟩, i, k⟩ hp
  simp only [labels, mem_product, mem_offDiag, mem_univ, true_and, pairs, mem_filter,
    mem_range]
  rw [mem_first] at hp
  obtain ⟨⟨hi, hk, hik⟩, hr, hr', hb⟩ := hp
  obtain ⟨hi₁, hi₂, _⟩ := slot_bounds hi
  obtain ⟨hk₁, _, hk₃⟩ := slot_bounds hk
  have hne : r ≠ b := fun e => h hi₂ hi₂ (by omega) hk₃ hk₃ (by omega)
    (hr.trans (e.trans hb.symm)) (hb.trans (e.symm.trans hr'.symm))
  exact ⟨hne, ⟨hi₁, hk₁⟩, hik⟩

private def weight (x : ℕ) := pairBound 3 (min 60 (671 - x) - (178 - x))

private lemma weight_le (c : Coloring) (x : ℕ) : weight x ≤ (first c x).card := by
  let f (i : ℕ) : Finset (Fin 3) := {paint c (x + i) (x + i)}
  have lower := card_le_repeats (slots x) univ f (fun _ _ => subset_univ _) (m := (slots x).card)
    (by simp [f])
  simp only [slots, Nat.card_Ico, Fintype.card_fin, card_univ] at lower
  apply lower.trans
  refine card_le_card_of_injOn (fun p : Σ _ : Fin 3, ℕ × ℕ =>
    ((p.1, paint c (x + p.2.2) (x + p.2.1)), p.2)) ?_ ?_
  · rintro ⟨r, i, k⟩ hp
    change (⟨r, (i, k)⟩ : Σ _ : Fin 3, ℕ × ℕ) ∈ repeats (slots x) univ f at hp
    simp only [repeats, mem_sigma, mem_univ, true_and, pairs, mem_filter, mem_product,
      f, mem_singleton] at hp
    obtain ⟨⟨⟨hi, hri⟩, hk, hrk⟩, hik⟩ := hp
    exact mem_first.mpr ⟨⟨hi, hk, hik⟩, hri.symm, hrk.symm, rfl⟩
  · rintro ⟨r, p⟩ _ ⟨s, q⟩ _ he
    obtain rfl : r = s := congrArg (fun a : Tag => a.1.1) he
    obtain rfl : p = q := congrArg Prod.snd he
    rfl

-- Among 120 consecutive window starts, record each matching tag together with the two starts'
-- offsets. There are only 6 · choose(60, 2) tag values before the offsets are attached.
private def second (c : Coloring) (t : ℕ) := repeats (range 120) labels (fun j => first c (t + j))

private lemma second_lower {c : Coloring} (h : Avoids c) (t : ℕ) :
    pairBound 10620 (∑ j ∈ range 120, weight (t + j)) ≤ (second c t).card := by
  rw [← card_labels]
  exact card_le_repeats _ _ _ (fun j _ => first_subset h (t + j))
    (sum_le_sum fun j _ => weight_le c (t + j))

-- Matching tags at x < y exclude both of their colors at the cross corner.
private lemma cross_ne {c : Coloring} (h : Avoids c) {r b : Fin 3} {i k x y : ℕ}
    (hx : ((r, b), i, k) ∈ first c x) (hy : ((r, b), i, k) ∈ first c y) (hxy : x < y) :
    paint c (y + k) (x + i) ≠ r ∧ paint c (y + k) (x + i) ≠ b := by
  rw [mem_first] at hx hy
  obtain ⟨⟨hi, hk, hik⟩, hri, _, hb⟩ := hx
  obtain ⟨⟨hi', hk', _⟩, _, hrk, hb'⟩ := hy
  have h₁ := (slot_bounds hi).2.1
  have h₂ := (slot_bounds hk).2.1
  have h₃ := (slot_bounds hk').2.2
  have h₄ := (slot_bounds hi').2.2
  exact ⟨fun e => h h₁ h₁ (by omega) h₃ h₃ (by omega) (hri.trans e.symm) (e.trans hrk.symm),
    fun e => h h₂ h₁ (by omega) h₃ h₄ (by omega) (hb.trans e.symm) (e.trans hb'.symm)⟩

-- If a repeated tag recurred at a later window origin, three of these cross corners would
-- form an L. Each must have the unique third color.
set_option maxRecDepth 4096 in
private lemma second_incompatible {c : Coloring} (h : Avoids c) {t u : ℕ} (htu : t < u)
    {p : Σ _ : Tag, ℕ × ℕ} (ht : p ∈ second c t) (hu : p ∈ second c u) : False := by
  rcases p with ⟨⟨⟨r, b⟩, i, k⟩, j, l⟩
  simp only [second, repeats, mem_sigma, labels, mem_product, mem_offDiag, mem_univ, true_and,
    pairs, mem_filter, mem_range] at ht hu
  obtain ⟨⟨hrb, _⟩, ⟨⟨_, htj⟩, _, htl⟩, hjl⟩ := ht
  obtain ⟨_, ⟨⟨_, huj⟩, _, hul⟩, _⟩ := hu
  have same : ∀ a b v w : Fin 3, a ≠ b → (v ≠ a ∧ v ≠ b) → (w ≠ a ∧ w ≠ b) → v = w := by decide
  have left := cross_ne h htj htl (by omega)
  have middle := cross_ne h htj hul (by omega)
  have right := cross_ne h huj hul (by omega)
  rw [mem_first] at htj htl huj hul
  exact h (slot_bounds htl.1.2.1).2.1 (slot_bounds htj.1.1).2.1 (by omega)
    (slot_bounds hul.1.2.1).2.2 (slot_bounds huj.1.1).2.2 (by omega)
    (same r b _ _ hrb left middle) (same r b _ _ hrb middle right)

private lemma count_disjoint_repeats {α : Type*} [DecidableEq α] (origins s : Finset ℕ)
    (u : Finset α) (f : ℕ → ℕ → Finset α)
    (hd : (origins : Set ℕ).PairwiseDisjoint fun t => repeats s u (f t)) :
    ∑ t ∈ origins, (repeats s u (f t)).card ≤ u.card * s.card.choose 2 := by
  have sub : (origins.biUnion fun t => repeats s u (f t)) ⊆ u.sigma (fun _ => pairs s) := by
    rw [biUnion_subset]
    rintro t _ ⟨a, j, l⟩ ht
    simp only [repeats, mem_sigma, pairs, mem_filter, mem_product] at ht ⊢
    exact ⟨ht.1, ⟨ht.2.1.1.1, ht.2.1.2.1⟩, ht.2.2⟩
  simpa only [card_biUnion hd, card_sigma, sum_const, Nat.nsmul_eq_mul,
    card_product_filter_lt] using card_le_card sub

set_option maxRecDepth 4096 in
private lemma total_upper {c : Coloring} (h : Avoids c) :
    ∑ t ∈ range 671, (second c t).card ≤ 75826800 := by
  have hd : (range 671 : Set ℕ).PairwiseDisjoint (second c) := by
    intro t _ u _ hne
    apply disjoint_left.mpr
    intro p ht hu
    exact hne.lt_or_gt.elim (fun htu => second_incompatible h htu ht hu)
      (fun hut => second_incompatible h hut hu ht)
  have bound := count_disjoint_repeats (range 671) (range 120) labels
    (fun t j => first c (t + j)) hd
  rw [card_labels, card_range] at bound
  exact bound.trans (by decide)

-- Prefix sums let the kernel check all 671 overlapping windows without resumming 120 terms
-- at each origin. Only the window lengths enter this calculation, never the coloring.
private def sumUpTo (f : ℕ → ℕ) : ℕ → ℕ := Nat.rec 0 (fun n s => Nat.add s (f n))

private lemma sumUpTo_eq (f : ℕ → ℕ) (n : ℕ) : sumUpTo f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sumUpTo]
  | succ n ih => rw [sum_range_succ, ← ih]; rfl

set_option maxRecDepth 4096 in
private lemma total_lower : (∑ t ∈ range 671, pairBound 10620 (∑ j ∈ range 120, weight (t + j))) =
    79070828 := by
  have window (t : ℕ) : ∑ j ∈ range 120, weight (t + j) =
      sumUpTo weight (t + 120) - sumUpTo weight t := by
    rw [sumUpTo_eq, sumUpTo_eq, sum_range_add, Nat.add_sub_cancel_left]
  simp_rw [window]
  rw [← sumUpTo_eq]
  decide +kernel

/-- **Three-coloring the 493 × 493 grid forces a monochromatic L.** Write
$[n] = \{1, \dots, n\}$. Every coloring of the grid $[493] \times [493]$ with $3$ colors contains
a monochromatic L: positive integers $x$, $y$, $d$ with $x + d \le 493$ and $y + d \le 493$ such
that the points $(x, y)$, $(x + d, y)$ and $(x + d, y + d)$ have the same color. Equivalently,
the grid Ramsey number $R_3(L)$, the least $n$ for which every coloring of $[n] \times [n]$ with
$3$ colors contains a monochromatic L, is at most $493$.

This is the paper's main bound. Since a larger grid contains every L of a smaller one, it implies
the bounds $772$, $1573$, $1804$ and $2593$.

Source: Isaac Mammel, William Smith, and Carl Yerger, *Ramsey Theory on the Integer
Grid: The "L" Problem*, INTEGERS 25 (2025), Article A21, Theorem 6. -/
public theorem gridLRamseyProperty_three_493 : GridLRamseyProperty 3 493 := by
  intro c
  by_contra hn
  have h : Avoids c := by
    intro x y u v hx hy hxu hu hv hdiag h₁ h₂
    apply hn
    refine ⟨x + 1 - 178, y + 1 - 178, u - x, by omega, by omega, by omega, ?_⟩
    rw [show x + 1 - 178 + (u - x) = u + 1 - 178 by omega,
      show y + 1 - 178 + (u - x) = v + 1 - 178 by omega]
    exact ⟨by omega, by omega, h₁, h₂⟩
  have count := (sum_le_sum (s := range 671) fun t _ => second_lower h t).trans (total_upper h)
  rw [total_lower] at count
  contradiction

end MetaMathlibExt
