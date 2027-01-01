/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Algebra.Order.Pi
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Tactic.Linarith

/-!
# When is the union of two boxes convex?

Two coordinate boxes may overlap without having a convex union. The obstruction is already
visible in one or two coordinates: a gap in one coordinate, or sides of the two boxes
protruding in different coordinates.
-/

public section

open Set

namespace ConvexBoxUnion

variable {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem reflect_coord {a b c d x : K} (hab : a ≤ b) (hcd : c ≤ d)
    (hx : x ∈ Icc (min a c) (max b d))
    (hm : (1 / 2 : K) * (projIcc a b hab x : K) + (1 / 2 : K) * (projIcc c d hcd x : K) ∈
      Icc a b) : x ∈ Icc a b := by
  constructor
  · by_contra! h
    have hc : c ≤ x := (min_le_iff.mp hx.1).resolve_left (not_le.mpr h)
    have ht : (projIcc c d hcd x : K) ≤ x := max_le hc (min_le_right ..)
    have H := hm.1
    rw [projIcc_of_le_left hab h.le] at H
    change a ≤ 1 / 2 * a + 1 / 2 * (projIcc c d hcd x : K) at H
    linarith
  · by_contra! h
    have hd : x ≤ d := (le_max_iff.mp hx.2).resolve_left (not_le.mpr h)
    have ht : x ≤ (projIcc c d hcd x : K) := by
      rw [coe_projIcc, min_eq_right hd]; exact le_max_right ..
    have H := hm.2
    rw [projIcc_of_right_le hab h.le] at H
    change 1 / 2 * b + 1 / 2 * (projIcc c d hcd x : K) ≤ b at H
    linarith

variable {a b c d : ι → K}

omit [Field K] [IsStrictOrderedRing K] in
private theorem inside : Icc a b ∪ Icc c d ⊆ Icc (a ⊓ c) (b ⊔ d) :=
  union_subset (Icc_subset_Icc inf_le_left le_sup_left) (Icc_subset_Icc inf_le_right le_sup_right)

/-- **A convex union of two boxes fills its bounding box.**
Let $A=[a,b]$ and $B=[c,d]$ be nonempty coordinate boxes in a product of copies of a linearly
ordered field. Their union is convex if and only if it is the box with lower bounds
$\min(a_i,c_i)$ and upper bounds $\max(b_i,d_i)$ in every coordinate.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.1, Exercise
8.1.13, p. 19, asks for an example where convexity fails under union. The bounding-box
characterization for arbitrary index sets is derived here. -/
theorem convex_iff_bounding_box (hab : a ≤ b) (hcd : c ≤ d) :
    Convex K (Icc a b ∪ Icc c d) ↔ Icc a b ∪ Icc c d = Icc (a ⊓ c) (b ⊔ d) := by
  constructor
  · intro h; apply Subset.antisymm inside; intro x hx
    let u (i : ι) : K := projIcc (a i) (b i) (hab i) (x i)
    let v (i : ι) : K := projIcc (c i) (d i) (hcd i) (x i)
    have hu : u ∈ Icc a b := ⟨fun i => (projIcc _ _ (hab i) _).2.1, fun i =>
      (projIcc _ _ (hab i) _).2.2⟩
    have hv : v ∈ Icc c d := ⟨fun i => (projIcc _ _ (hcd i) _).2.1, fun i =>
      (projIcc _ _ (hcd i) _).2.2⟩
    have hm := h (Or.inl hu) (Or.inr hv) (a := (1/2 : K)) (b := (1/2 : K))
      (by norm_num) (by norm_num) (by norm_num)
    rcases hm with hm | hm
    · left
      have H (i : ι) := reflect_coord (hab i) (hcd i) ⟨hx.1 i, hx.2 i⟩ ⟨hm.1 i, hm.2 i⟩
      exact ⟨fun i => (H i).1, fun i => (H i).2⟩
    · right
      have H (i : ι) : x i ∈ Icc (c i) (d i) := by
        apply reflect_coord (hcd i) (hab i)
        · rw [min_comm, max_comm]; exact ⟨hx.1 i, hx.2 i⟩
        · rw [add_comm]; exact ⟨hm.1 i, hm.2 i⟩
      exact ⟨fun i => (H i).1, fun i => (H i).2⟩
  · intro h; rw [h]; exact convex_Icc _ _

omit [Field K] [IsStrictOrderedRing K] in
private theorem box_iff {l u x : ι → K} : x ∈ Icc l u ↔ ∀ i, x i ∈ Icc (l i) (u i) :=
  ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

/-- **Coordinate tests for a convex union of two boxes.**
Let $A=\prod_i A_i$ and $B=\prod_i B_i$ be nonempty products of closed bounded intervals over
a linearly ordered field. Their union is convex precisely when $A_i$ meets $B_i$ for every
$i$, and, for every ordered pair $i\ne j$, either $A_i\subseteq B_i$ or $B_j\subseteq A_j$.
Singleton intervals are allowed.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.1, Exercise
8.1.13, p. 19, asks about nonconvex unions. The necessary and sufficient coordinate tests
are derived here. -/
theorem convex_iff_coordinates (hab : a ≤ b) (hcd : c ≤ d) :
    Convex K (Icc a b ∪ Icc c d) ↔ (∀ i, c i ≤ b i ∧ a i ≤ d i) ∧
      ∀ i j, i ≠ j → Icc (a i) (b i) ⊆ Icc (c i) (d i) ∨ Icc (c j) (d j) ⊆ Icc (a j) (b j) := by
  classical
  rw [convex_iff_bounding_box hab hcd, Subset.antisymm_iff]; simp only [inside, true_and]
  let L := a ⊓ c
  let U := b ⊔ d
  have hlu : L ≤ U := inf_le_left.trans (hab.trans le_sup_left)
  have update_mem {x : ι → K} (hx : x ∈ Icc L U) (i : ι) {s : K} (hs : s ∈ Icc (L i) (U i)) :
      Function.update x i s ∈ Icc L U := by
    apply box_iff.mpr; intro k; by_cases h : k = i
    · subst k; simpa using hs
    · simpa only [Function.update_of_ne h] using box_iff.mp hx k
  have lower : L ∈ Icc L U := left_mem_Icc.mpr hlu
  constructor
  · intro h
    have cover (i : ι) {s : K} (hs : s ∈ Icc (L i) (U i)) :
        s ∈ Icc (a i) (b i) ∪ Icc (c i) (d i) := by
      rcases h (update_mem lower i hs) with H | H
      · left; simpa using box_iff.mp H i
      · right; simpa using box_iff.mp H i
    constructor
    · intro i; constructor
      · by_contra! H
        have hz := cover i (s := (b i + c i)/2) ⟨by
          change min (a i) (c i) ≤ _; linarith [min_le_left (a i) (c i), hab i], by
          change _ ≤ max (b i) (d i); linarith [le_max_right (b i) (d i), hcd i]⟩
        rcases hz with h | h <;> linarith [h.1, h.2]
      · by_contra! H
        have hz := cover i (s := (d i + a i)/2) ⟨by
          change min (a i) (c i) ≤ _; linarith [min_le_right (a i) (c i), hcd i], by
          change _ ≤ max (b i) (d i); linarith [le_max_left (b i) (d i), hab i]⟩
        rcases hz with h | h <;> linarith [h.1, h.2]
    · intro i j hij; by_contra! H
      obtain ⟨s, hs, hn⟩ := not_subset.mp H.1
      obtain ⟨t, ht, hm⟩ := not_subset.mp H.2
      have hs' : s ∈ Icc (L i) (U i) := ⟨(min_le_left ..).trans hs.1, hs.2.trans (le_max_left ..)⟩
      have ht' : t ∈ Icc (L j) (U j) := ⟨(min_le_right ..).trans ht.1, ht.2.trans (le_max_right ..)⟩
      rcases h (update_mem (update_mem lower i hs') j ht') with z | z
      · exact hm (by simpa using box_iff.mp z j)
      · exact hn (by simpa [Function.update_of_ne hij] using box_iff.mp z i)
  · rintro ⟨overlap, cross⟩ x hx
    have hc (i : ι) : x i ∈ Icc (a i) (b i) ∪ Icc (c i) (d i) := by
      rw [Icc_union_Icc' (overlap i).1 (overlap i).2]; exact ⟨hx.1 i, hx.2 i⟩
    by_cases ha : x ∈ Icc a b
    · exact Or.inl ha
    · right; obtain ⟨j, hj⟩ := Classical.not_forall.mp (box_iff.not.mp ha)
      apply box_iff.mpr; intro i
      by_contra hi
      have hij : i ≠ j := by rintro rfl; exact (hc i).elim hj hi
      exact (cross i j hij).elim (fun s => hi (s ((hc i).resolve_right hi)))
        (fun s => hj (s ((hc j).resolve_left hj)))

/-- **Classification by nesting or by a single varying coordinate.**
For two nonempty closed coordinate boxes over a linearly ordered field, the union is convex
exactly in these cases: one box contains the other, or there is a coordinate where the two
intervals meet and the intervals in every other coordinate are equal.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.1, Exercise
8.1.13, p. 19, asks for a counterexample to preservation of convexity by unions. The
classification of all convex two-box unions is derived here. -/
theorem convex_iff_nested_or_one_coordinate (hab : a ≤ b) (hcd : c ≤ d) :
    Convex K (Icc a b ∪ Icc c d) ↔ Icc a b ⊆ Icc c d ∨ Icc c d ⊆ Icc a b ∨
      ∃ i, c i ≤ b i ∧ a i ≤ d i ∧ ∀ j, j ≠ i → Icc (a j) (b j) = Icc (c j) (d j) := by
  classical
  constructor
  · intro h
    obtain ⟨overlap, cross⟩ := (convex_iff_coordinates hab hcd).mp h
    by_cases ha : ∀ i, Icc (a i) (b i) ⊆ Icc (c i) (d i)
    · exact Or.inl fun x hx => box_iff.mpr fun i => ha i (box_iff.mp hx i)
    by_cases hb : ∀ j, Icc (c j) (d j) ⊆ Icc (a j) (b j)
    · exact Or.inr (Or.inl fun x hx => box_iff.mpr fun j => hb j (box_iff.mp hx j))
    obtain ⟨i, hi⟩ := Classical.not_forall.mp ha
    obtain ⟨j, hj⟩ := Classical.not_forall.mp hb
    have he : i = j := by by_contra hij; exact (cross i j hij).elim hi hj
    subst j
    exact Or.inr (Or.inr ⟨i, (overlap i).1, (overlap i).2, fun k hk =>
      Subset.antisymm ((cross k i hk).resolve_right hj) ((cross i k hk.symm).resolve_left hi)⟩)
  · rintro (h | h | ⟨i, h₁, h₂, he⟩)
    · rw [union_eq_right.mpr h]; exact convex_Icc _ _
    · rw [union_eq_left.mpr h]; exact convex_Icc _ _
    · apply (convex_iff_coordinates hab hcd).mpr; constructor
      · intro j; by_cases hj : j = i
        · subst j; exact ⟨h₁, h₂⟩
        · have hz := (Icc_subset_Icc_iff (hab j)).mp (he j hj).le
          exact ⟨hz.1.trans (hab j), (hab j).trans hz.2⟩
      · intro j k hjk; by_cases hj : j = i
        · subst j; exact Or.inr (he k hjk.symm).ge
        · exact Or.inl (he j hj).le

end ConvexBoxUnion
