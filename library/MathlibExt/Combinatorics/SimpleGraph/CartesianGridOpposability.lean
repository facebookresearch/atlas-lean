/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
public import MathlibExt.Combinatorics.SimpleGraph.SnortOppositions
import Mathlib.Data.Fin.Rev
import MathlibExt.GameTheory.SnortAlmostOppositionStrategy
import MathlibExt.GameTheory.SnortOppositionStrategy

/-!
# Opposability of Cartesian grids

A Cartesian grid $P_{n_1} \square \cdots \square P_{n_k}$ with positive side lengths is almost
opposable if and only if at most one side length is even, and it is opposable if at least two
side lengths are even.

Every case uses the reflection $x_i \mapsto n_i - 1 - x_i$ of all coordinates, an involutive
automorphism of the grid. A vertex $x$ and its image differ in coordinate $i$ unless
$2 x_i + 1 = n_i$, so they differ in every coordinate of even side length.

* If at least two side lengths are even, every vertex differs from its image in at least two
  coordinates, so the reflection is an opposition.
* If at most one side length is even and all side lengths are positive, delete the vertices that
  the reflection fixes or maps to a neighbour: the middle vertex when every side length is odd,
  and the two middle vertices when one side length is even. They lie in the closed neighbourhood
  of the vertex with coordinates $\lfloor (n_i - 1)/2 \rfloor$, and the reflection restricts to
  an opposition of the remaining graph.
* No finite graph is both opposable and almost opposable, since the second player wins Snort on
  an opposable graph and the first player wins Snort on an almost opposable graph. So a grid with
  at least two even side lengths is not almost opposable.

The printed proof derives the opposability from Corollary 1 and the almost opposability from
Theorem 7, by induction on the number of factors; the reflection handles all factors at once.
It does not argue the converse, that a grid with at least two even side lengths is not almost
opposable, which follows from Lemmas 1 and 3 as above.

## Main results

* `cartesianGrid_opposability`: the characterization above.

## References

* Rylo Ashmore, Beth Ann Austin, Alfie M. Davies, Danny Dyer, and William Kellough,
  *On Graph Automorphisms Related to SNORT*, INTEGERS 26 (2026), Article G2, pp. 1–28,
  Corollary 4 (p. 19), with Lemma 1 (§2, p. 4) and Lemma 3 (§4, p. 14) for the Snort outcomes.
* `MathlibExt.Combinatorics.SimpleGraph.StrongGridOpposability`, `isAlmostOpposable_strongGrid`
  (reflecting all coordinates and restricting the reflection outside the middle vertices).
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Cartesian grid.** For $k \in \mathbb{N}$ and side lengths $n_1, \dots, n_k \in \mathbb{N}$,
the $k$-dimensional Cartesian grid has as vertices the tuples $(x_1, \dots, x_k)$ of integers
with $0 \le x_i < n_i$ for each $i$, and two tuples are adjacent when they differ in exactly one
coordinate, and there by exactly one. It is the Cartesian product
$P_{n_1} \square \cdots \square P_{n_k}$ of the paths $P_{n_i}$ on $n_i$ vertices.

Source: Ashmore, Austin, Davies, Dyer, Kellough, *On Graph Automorphisms
Related to SNORT*, INTEGERS 26 (2026), Article G2, Corollary 4 (Cartesian
grids). -/
def cartesianGrid {k : ℕ} (n : Fin k → ℕ) : SimpleGraph ((i : Fin k) → Fin (n i)) :=
  SimpleGraph.fromRel fun x y => ∃ i, (x i : ℕ) + 1 = y i ∧ ∀ j, j ≠ i → x j = y j

instance instDecidableRelCartesianGridAdj {k : ℕ} (n : Fin k → ℕ) :
    DecidableRel (cartesianGrid n).Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ _))

end

variable {k : ℕ} {n : Fin k → ℕ}

-- Adjacent vertices of a Cartesian grid differ by one in one coordinate and agree in the others.
public theorem cartesianGrid_adj {x y : (i : Fin k) → Fin (n i)} :
    (cartesianGrid n).Adj x y ↔
      ∃ i, ((x i : ℕ) + 1 = y i ∨ (y i : ℕ) + 1 = x i) ∧ ∀ j, j ≠ i → x j = y j := by
  rw [cartesianGrid, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, ⟨i, hi, hj⟩ | ⟨i, hi, hj⟩⟩
    · exact ⟨i, Or.inl hi, hj⟩
    · exact ⟨i, Or.inr hi, fun j hji => (hj j hji).symm⟩
  · rintro ⟨i, hi, hj⟩
    refine ⟨fun h => ?_, hi.imp (fun hi => ⟨i, hi, hj⟩)
      fun hi => ⟨i, hi, fun j hji => (hj j hji).symm⟩⟩
    subst h
    omega

-- The reflection `x i ↦ n i - 1 - x i` of all coordinates.
private def reflect (n : Fin k → ℕ) : Equiv.Perm ((i : Fin k) → Fin (n i)) :=
  Equiv.piCongrRight fun _ => Fin.revPerm

private theorem reflect_val (x : (i : Fin k) → Fin (n i)) (i : Fin k) :
    (reflect n x i : ℕ) = n i - (x i + 1) :=
  Fin.val_rev _

private theorem reflect_involutive : Function.Involutive (reflect n) := fun x =>
  funext fun i => Fin.rev_rev (x i)

-- The reflection is an automorphism of the grid.
private def reflectIso (n : Fin k → ℕ) : cartesianGrid n ≃g cartesianGrid n :=
  ⟨reflect n, by
    intro x y
    simp only [cartesianGrid_adj]
    refine exists_congr fun i => and_congr ?_ (forall₂_congr fun j _ => Fin.rev_inj)
    rw [reflect_val, reflect_val]
    have := (x i).isLt
    have := (y i).isLt
    omega⟩

-- A coordinate of even side length has no middle value, so the reflection moves it.
private theorem reflect_ne_of_even (x : (i : Fin k) → Fin (n i)) {i : Fin k}
    (hi : Even (n i)) : reflect n x i ≠ x i := by
  intro h
  have h' := congrArg Fin.val h
  rw [reflect_val] at h'
  obtain ⟨t, ht⟩ := hi
  have := (x i).isLt
  omega

private theorem isOpposition_reflectIso {i₁ i₂ : Fin k} (hne : i₁ ≠ i₂) (h₁ : Even (n i₁))
    (h₂ : Even (n i₂)) : IsOpposition (cartesianGrid n) (reflectIso n) := by
  intro x
  refine ⟨reflect_involutive x, fun h => reflect_ne_of_even x h₁ (congrFun h i₁), fun h => ?_⟩
  obtain ⟨i, -, hj⟩ := cartesianGrid_adj.mp h
  by_cases hi : i₁ = i
  · exact reflect_ne_of_even x h₂ (hj i₂ fun h => hne (hi.trans h.symm)).symm
  · exact reflect_ne_of_even x h₁ (hj i₁ hi).symm

-- The vertex whose coordinates are the lower middles `(n i - 1) / 2`.
private def lowerMiddle (hn : ∀ i, 1 ≤ n i) : (i : Fin k) → Fin (n i) :=
  fun i => ⟨(n i - 1) / 2, by have := hn i; omega⟩

private theorem lowerMiddle_val (hn : ∀ i, 1 ≤ n i) (i : Fin k) :
    (lowerMiddle hn i : ℕ) = (n i - 1) / 2 :=
  rfl

-- With at most one even side length, the reflection fixes the lower middle vertex or maps it
-- to a neighbour.
private theorem lowerMiddle_near (hn : ∀ i, 1 ≤ n i)
    (h : (Finset.univ.filter fun i => Even (n i)).card ≤ 1) :
    lowerMiddle hn = reflect n (lowerMiddle hn) ∨
      (cartesianGrid n).Adj (lowerMiddle hn) (reflect n (lowerMiddle hn)) := by
  have hodd (j l : Fin k) (hj : Even (n j)) (hl : l ≠ j) : Odd (n l) := by
    rw [← Nat.not_even_iff_odd]
    intro he
    exact hl (Finset.card_le_one.mp h l (by simp [he]) j (by simp [hj]))
  by_cases he : ∃ j, Even (n j)
  · obtain ⟨j, hj⟩ := he
    right
    refine cartesianGrid_adj.mpr ⟨j, Or.inl ?_, fun l hl => Fin.ext ?_⟩
    · rw [reflect_val, lowerMiddle_val]
      obtain ⟨t, ht⟩ := hj
      have := hn j
      omega
    · rw [reflect_val, lowerMiddle_val]
      obtain ⟨t, ht⟩ := hodd j l hj hl
      omega
  · left
    funext i
    apply Fin.ext
    rw [reflect_val, lowerMiddle_val]
    obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp fun hi => he ⟨i, hi⟩
    omega

-- Every vertex that the reflection fixes or maps to a neighbour is the lower middle vertex or
-- adjacent to it.
private theorem mem_insert_neighborSet_lowerMiddle (hn : ∀ i, 1 ≤ n i)
    {x : (i : Fin k) → Fin (n i)}
    (hx : x = reflect n x ∨ (cartesianGrid n).Adj x (reflect n x)) :
    x ∈ insert (lowerMiddle hn) ((cartesianGrid n).neighborSet (lowerMiddle hn)) := by
  rw [Set.mem_insert_iff, SimpleGraph.mem_neighborSet]
  rcases hx with hx | hx
  · left
    funext i
    apply Fin.ext
    have hxi := congrArg Fin.val (congrFun hx i)
    rw [reflect_val] at hxi
    rw [lowerMiddle_val]
    have := (x i).isLt
    omega
  · obtain ⟨i, hi, hj⟩ := cartesianGrid_adj.mp hx
    have hother (j : Fin k) (hji : j ≠ i) : x j = lowerMiddle hn j := by
      apply Fin.ext
      have hxj := congrArg Fin.val (hj j hji)
      rw [reflect_val] at hxj
      rw [lowerMiddle_val]
      have := (x j).isLt
      omega
    rw [reflect_val] at hi
    have hxi := (x i).isLt
    rcases hi with hi | hi
    · left
      funext j
      by_cases hji : j = i
      · subst hji
        apply Fin.ext
        rw [lowerMiddle_val]
        omega
      · exact hother j hji
    · right
      refine cartesianGrid_adj.mpr ⟨i, Or.inl ?_, fun j hji => (hother j hji).symm⟩
      rw [lowerMiddle_val]
      omega

-- The second player wins Snort on an opposable graph and the first player wins Snort on an
-- almost opposable graph, so no finite graph is both opposable and almost opposable.
private theorem not_isAlmostOpposable_of_isOpposable {V : Type*} [Finite V] {G : SimpleGraph V}
    (h : IsOpposable G) : ¬ IsAlmostOpposable G := by
  classical
  have := Fintype.ofFinite V
  intro h'
  have hsecond := snortSecondPlayerWins_of_isOpposable G h
  have hfirst := snortFirstPlayerWins_of_isAlmostOpposable G h'
  rw [SnortFirstPlayerWins] at hfirst
  rw [SnortSecondPlayerWins, hfirst] at hsecond
  contradiction

/-- **Opposability of Cartesian grids.** Let $k \in \mathbb{N}$ and $n_1, \dots, n_k \ge 1$, and
let $G = P_{n_1} \square \cdots \square P_{n_k}$ be the $k$-dimensional Cartesian grid, the
Cartesian product of the paths $P_{n_i}$ on $n_i$ vertices (for $k = 0$, the single-vertex graph
with no edges). Then $G$ is almost opposable if and only if at most one of $n_1, \dots, n_k$ is
even, and $G$ is opposable if more than one of them is even.

Source: Ashmore, Austin, Davies, Dyer, Kellough, *On Graph Automorphisms
Related to SNORT*, INTEGERS 26 (2026), Article G2, Corollary 4.
The source assumes $k \ge 1$; the zero-dimensional single-vertex case $k = 0$ is derived here. -/
public theorem cartesianGrid_opposability {k : ℕ} (n : Fin k → ℕ)
    (hn : ∀ i, 1 ≤ n i) :
    (IsAlmostOpposable (cartesianGrid n) ↔ (Finset.univ.filter fun i => Even (n i)).card ≤ 1) ∧
      (1 < (Finset.univ.filter fun i => Even (n i)).card → IsOpposable (cartesianGrid n)) := by
  have hopp (h : 1 < (Finset.univ.filter fun i => Even (n i)).card) :
      IsOpposable (cartesianGrid n) := by
    obtain ⟨i₁, h₁, i₂, h₂, hne⟩ := Finset.one_lt_card.mp h
    rw [Finset.mem_filter] at h₁ h₂
    exact ⟨reflectIso n, isOpposition_reflectIso hne h₁.2 h₂.2⟩
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, hopp⟩
  · by_contra hlt
    exact not_isAlmostOpposable_of_isOpposable (hopp (not_le.mp hlt)) h
  · -- Delete the vertices that the reflection fixes or maps to a neighbour.
    let S : Set ((i : Fin k) → Fin (n i)) :=
      {x | x = reflect n x ∨ (cartesianGrid n).Adj x (reflect n x)}
    have hS (x) (hx : x ∉ S) : reflectIso n x ∉ S ∧ (cartesianGrid n)ᶜ.Adj x (reflectIso n x) := by
      refine ⟨fun hrx => hx ?_, (SimpleGraph.compl_adj _ _ _).mpr
        ⟨fun h => hx (Or.inl h), fun h => hx (Or.inr h)⟩⟩
      change reflect n x = reflect n (reflect n x) ∨
        (cartesianGrid n).Adj (reflect n x) (reflect n (reflect n x)) at hrx
      rw [reflect_involutive x] at hrx
      exact hrx.imp Eq.symm SimpleGraph.Adj.symm
    obtain ⟨f, hf, -⟩ :=
      (exists_compatible_opposition_iff (S := S) (α := reflectIso n) reflect_involutive).mpr hS
    exact ⟨lowerMiddle hn, S, lowerMiddle_near hn h,
      fun x hx => mem_insert_neighborSet_lowerMiddle hn hx, f, hf⟩

end MetaMathlibExt
