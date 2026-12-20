/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Prod
public import Mathlib.Data.ZMod.Basic

/-!
# The diagonal map on a checkerboard torus

A face is a set of vertices, not just the index of its lower left corner. Two faces meet
in a single vertex precisely when their two coordinate intervals each meet in one point.
-/

@[expose] public section

namespace CheckerboardTorus

variable {n ℓ : ℕ}

/-- For $n$ a natural number, $F_{i,j}$ is the set $\{i,i+1\}\times\{j,j+1\}$
with coordinates modulo $n$ (integer coordinates if $n=0$). -/
def face (i j : ZMod n) : Set (ZMod n × ZMod n) :=
  {i, i + 1} ×ˢ {j, j + 1}

/-- With coordinates modulo a natural number $n$ (over the integers if $n=0$),
map $(u,v)$ to the unit square based at $(u+v,u-v)$, represented by its vertex set. -/
def diagonal (p : ZMod n × ZMod n) : Set (ZMod n × ZMod n) :=
  face (p.1 + p.2) (p.1 - p.2)

/-- For natural $\ell$ and integers $i,j$, their sum is even exactly when the sum of their
classes modulo $2\ell$ is a double. For $\ell=0$ the classes are integers. -/
theorem even_add_intCast_iff (ℓ : ℕ) (i j : ℤ) :
    Even ((i : ZMod (2 * ℓ)) + j) ↔ Even (i + j) := by
  rw [← Int.cast_add]
  constructor
  · rintro ⟨k, hk⟩
    have h := congrArg (ZMod.castHom (dvd_mul_right 2 ℓ) (ZMod 2)) hk
    rw [map_intCast, map_add, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul] at h
    exact ZMod.intCast_eq_zero_iff_even.mp h
  · exact Even.map (Int.castRingHom _)

/-- For any point modulo $2\ell$, the diagonal map gives a face whose base coordinates
have even sum. Here $\ell$ is natural, with $\ell=0$ giving the integer grid. -/
theorem diagonal_even (p : ZMod (2 * ℓ) × ZMod (2 * ℓ)) :
    ∃ i j, Even (i + j) ∧ diagonal p = face i j :=
  ⟨p.1 + p.2, p.1 - p.2, ⟨p.1, by grind⟩, rfl⟩

variable [Fact (2 < n)]

private theorem step_ne (x : ZMod n) : x + 1 ≠ x - 1 := by
  rw [sub_eq_add_neg, ne_eq, add_left_cancel_iff]
  exact ZMod.neg_one_ne_one.symm

private theorem edge_inter_singleton_iff (x y : ZMod n) :
    (∃ z, ({x, x + 1} : Set _) ∩ {y, y + 1} = {z}) ↔ y = x + 1 ∨ y = x - 1 := by
  have h := step_ne x
  simp only [Set.ext_iff, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨z, hz⟩
    have := (hz z).mpr rfl
    have h₀ := hz x
    have h₁ := hz (x + 1)
    rw [eq_sub_iff_add_eq]
    grind
  · rintro (rfl | rfl)
    · rw [ne_eq, eq_sub_iff_add_eq] at h
      exact ⟨x + 1, by grind⟩
    · rw [sub_add_cancel]
      exact ⟨x, by grind⟩

private theorem face_inter_singleton_iff (a b i j : ZMod n) :
    (∃ p, face a b ∩ face i j = {p}) ↔
      (i = a + 1 ∨ i = a - 1) ∧ (j = b + 1 ∨ j = b - 1) := by
  simp only [face, Set.prod_inter_prod, Prod.exists, ← Set.singleton_prod_singleton,
    Set.prod_eq_prod_iff, Set.singleton_ne_empty, or_self, and_false, or_false,
    exists_and_left, exists_and_right, edge_inter_singleton_iff]

private theorem face_eq_iff (a b i j : ZMod n) : face a b = face i j ↔ a = i ∧ b = j := by
  have edge_eq (x y : ZMod n) : ({x, x + 1} : Set _) = {y, y + 1} ↔ x = y := by
    have h := step_ne y
    rw [Set.pair_eq_pair_iff, ← eq_sub_iff_add_eq]
    grind
  have h : (face a b).Nonempty := ⟨(a, b), by simp [face]⟩
  rw [face, face, Set.prod_eq_prod_iff_of_nonempty h, edge_eq, edge_eq]

/-- Let $\ell\ge 2$ be an integer. With both coordinates taken modulo $2\ell$, write
$F_{i,j}=\{i,i+1\}\times\{j,j+1\}$ and $g(u,v)=F_{u+v,u-v}$. At every point $(u,v)$,
$g$ sends the four axial neighbors $(u\pm1,v)$ and $(u,v\pm1)$ bijectively onto those
faces $F_{i,j}$ with even $i+j$ that meet $g(u,v)$ in exactly one vertex.

Source: ATLAS roadmap `af_0d0b7dd2eb6b832c3e8b0217`, which credits [C. T. Li,
*The undecidability of conditional affine information inequalities and conditional independence
implication with a binary constraint*, IEEE Transactions on Information Theory 68 (2022)
(arXiv:2104.05634v4, §IV-E, p. 11)][li2022undecidability] (not read; unverified) -/
theorem diagonal_bijOn_neighbors (hℓ : 2 ≤ ℓ) (u v : ZMod (2 * ℓ)) :
    Set.BijOn diagonal {(u + 1, v), (u - 1, v), (u, v + 1), (u, v - 1)}
      {F | (∃ i j, Even (i + j) ∧ F = face i j) ∧ ∃ p, diagonal (u, v) ∩ F = {p}} := by
  have : Fact (2 < 2 * ℓ) := ⟨by omega⟩
  refine ⟨fun p hp ↦ ⟨diagonal_even p, ?_⟩, ?_, ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    simp only [diagonal, face_inter_singleton_iff]
    grind
  · intro p hp q hq he
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
    simp only [diagonal, face_eq_iff] at he
    have h₁ := step_ne (u + v)
    have h₂ := step_ne (u - v)
    grind
  · rintro F ⟨⟨i, j, _, rfl⟩, h⟩
    simp only [diagonal, face_inter_singleton_iff] at h
    simp only [Set.image_insert_eq, Set.image_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, diagonal, face_eq_iff]
    grind

end CheckerboardTorus
