/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.PresentedMonoid.Basic
public import MathlibExt.GroupTheory.ArtinGroup

/-!
# Artin monoids (Artin–Tits monoids) of a Coxeter matrix

Given a Coxeter matrix `M` over an index type `B`, its **Artin monoid** is the monoid presented by
generators `s i`, one for each `i : B`, subject only to the braid relations

`s i * s j * s i * ⋯ = s j * s i * s j * ⋯`   (both words of length `M i j`),

one for each pair of distinct generators with a finite entry `M i j ≠ ∞`, where `∞` is encoded as
`M i j = 0`. The Artin group `M.ArtinGroup` of `MathlibExt.GroupTheory.ArtinGroup` has the same
presentation as a group, so there is a homomorphism `CoxeterMatrix.ArtinMonoid.toArtinGroup` from
the Artin monoid to the Artin group that maps generators to generators. For the type `Aₘ` Coxeter
matrix, the Artin monoid is the monoid of positive braids on `m + 1` strands.

The two sides of a braid relation have the same number of factors, so all words in the generators
that represent a given element have the same length. This number is the length of the element.

## Main definitions

* `CoxeterMatrix.artinMonoidRel M`: the braid relations of `M`, as a relation between words.
* `CoxeterMatrix.ArtinMonoid M`: the Artin monoid of `M`.
* `CoxeterMatrix.ArtinMonoid.of M i`: the generator `s i`.
* `CoxeterMatrix.ArtinMonoid.toArtinGroup M`: the homomorphism to the Artin group of `M`.
* `CoxeterMatrix.ArtinMonoid.length x`: the length of an element.

## Tags

Artin monoid, Artin–Tits monoid, positive braid monoid, Coxeter matrix, presented monoid
-/

@[expose] public section

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B)

/-- **Braid relations between words.** Let $M = (m_{ij})$ be a Coxeter matrix over an index type
$B$, where $m_{ij} = 0$ encodes $m_{ij} = \infty$. Two words $u$ and $v$ in the free monoid on $B$
are related when, for some distinct $i, j \in B$ with $m_{ij} \neq 0$, they are the alternating
words $u = i j i \cdots$ and $v = j i j \cdots$ of length $m_{ij}$. -/
def artinMonoidRel (u v : FreeMonoid B) : Prop :=
  ∃ i j, i ≠ j ∧ M i j ≠ 0 ∧
    u = alternatingWord (FreeMonoid.of i) (FreeMonoid.of j) (M i j) ∧
    v = alternatingWord (FreeMonoid.of j) (FreeMonoid.of i) (M i j)

/-- **Artin monoid.** Let $M = (m_{ij})_{i, j \in B}$ be a Coxeter matrix over an index type $B$,
where $m_{ij} = 0$ encodes $m_{ij} = \infty$. The Artin monoid (Artin–Tits monoid) of $M$ is the
monoid presented by generators $s_i$, one for each $i \in B$, subject only to the braid relations:
for all distinct $i, j \in B$ with $m_{ij} \neq 0$, the alternating words $s_i s_j s_i \cdots$ and
$s_j s_i s_j \cdots$ of length $m_{ij}$ are equal. -/
abbrev ArtinMonoid := PresentedMonoid M.artinMonoidRel

namespace ArtinMonoid

/-- **Generators of the Artin monoid.** For a Coxeter matrix $M$ over an index type $B$ and
$i \in B$, the generator $s_i$ of the Artin monoid of $M$ is the class of the one-letter word
$i$. -/
def of (i : B) : M.ArtinMonoid := PresentedMonoid.of _ i

/-- **Braid relations in the Artin monoid.** Let $M = (m_{ij})$ be a Coxeter matrix over an index
type $B$, where $m_{ij} = 0$ encodes $m_{ij} = \infty$, and let $s_i$ ($i \in B$) be the generators
of the Artin monoid of $M$. For distinct $i, j \in B$ with $m_{ij} \neq 0$, the alternating words
$s_i s_j s_i \cdots$ and $s_j s_i s_j \cdots$ of length $m_{ij}$ are equal in the Artin monoid. -/
theorem braid_relation {i j : B} (hij : i ≠ j) (h : M i j ≠ 0) :
    alternatingWord (of M i) (of M j) (M i j) = alternatingWord (of M j) (of M i) (M i j) := by
  have := PresentedMonoid.mk_eq_mk_of_rel (rels := M.artinMonoidRel) ⟨i, j, hij, h, rfl, rfl⟩
  rwa [map_alternatingWord, map_alternatingWord] at this

/-- **From the Artin monoid to the Artin group.** For a Coxeter matrix $M$ over an index type $B$,
the monoid homomorphism from the Artin monoid of $M$ to the Artin group of $M$ that maps the
generator $s_i$ of the monoid to the generator $s_i$ of the group, for every $i \in B$. -/
def toArtinGroup : M.ArtinMonoid →* M.ArtinGroup :=
  PresentedMonoid.lift (ArtinGroup.of M) (by
    rintro _ _ ⟨i, j, hij, h, rfl, rfl⟩
    simp only [map_alternatingWord, FreeMonoid.lift_eval_of]
    exact ArtinGroup.braid_relation M hij h)

/-- **Generators map to generators.** For a Coxeter matrix $M$ over an index type $B$ and $i \in B$,
the canonical homomorphism from the Artin monoid of $M$ to the Artin group of $M$ maps the generator
$s_i$ of the monoid to the generator $s_i$ of the group. -/
@[simp]
theorem toArtinGroup_of (i : B) : toArtinGroup M (of M i) = ArtinGroup.of M i := rfl

variable {M}

/-- **Products of generators are classes of words.** Let $M$ be a Coxeter matrix over an index type
$B$. For every word $w = i_1 i_2 \cdots i_n$ with letters in $B$, the product
$s_{i_1} s_{i_2} \cdots s_{i_n}$ of generators of the Artin monoid of $M$ is the class of $w$, that
is, the image of $w$ under the quotient map from the free monoid on $B$ to the Artin monoid. -/
theorem prod_map_of (w : List B) :
    (w.map (of M)).prod = PresentedMonoid.mk M.artinMonoidRel (FreeMonoid.ofList w) := by
  have h : FreeMonoid.lift (of M) = PresentedMonoid.mk M.artinMonoidRel :=
    FreeMonoid.hom_eq fun _ => rfl
  rw [← h, FreeMonoid.lift_ofList]

/-- **Every element is a product of generators.** Let $M$ be a Coxeter matrix over an index type
$B$. For every element $x$ of the Artin monoid of $M$ there are $n \geq 0$ and
$i_1, \ldots, i_n \in B$ with $x = s_{i_1} \cdots s_{i_n}$, where the empty product is $1$. -/
theorem exists_prod_map_of_eq (x : M.ArtinMonoid) : ∃ w : List B, (w.map (of M)).prod = x := by
  induction x using PresentedMonoid.inductionOn with
  | h w => exact ⟨w.toList, prod_map_of _⟩

/-- **Length in the Artin monoid.** Let $M$ be a Coxeter matrix over an index type $B$. The length
of an element $x$ of the Artin monoid of $M$ is the number of factors of any expression of $x$ as a
product of generators $s_i$ ($i \in B$). It does not depend on the expression, because the two sides
of a braid relation have equally many factors. -/
def length (x : M.ArtinMonoid) : ℕ :=
  (PresentedMonoid.lift (M := Multiplicative ℕ) (fun _ => .ofAdd 1) (by
    rintro _ _ ⟨i, j, -, -, rfl, rfl⟩
    simp only [map_alternatingWord, FreeMonoid.lift_eval_of]) x).toAdd

/-- **The identity has length zero.** Let $M$ be a Coxeter matrix. The identity element of the Artin
monoid of $M$ has length $0$. -/
@[simp] theorem length_one : length (1 : M.ArtinMonoid) = 0 := by simp [length]

/-- **Length is additive.** Let $M$ be a Coxeter matrix. For all elements $x$ and $y$ of the Artin
monoid of $M$, the length of $x y$ is the sum of the lengths of $x$ and $y$. -/
@[simp] theorem length_mul (x y : M.ArtinMonoid) : length (x * y) = length x + length y := by
  simp [length]

/-- **Generators have length one.** Let $M$ be a Coxeter matrix over an index type $B$. For every
$i \in B$, the generator $s_i$ of the Artin monoid of $M$ has length $1$. -/
@[simp] theorem length_of (i : B) : length (of M i) = 1 := rfl

/-- **Length of a product of generators.** Let $M$ be a Coxeter matrix over an index type $B$. For
all $n \geq 0$ and $i_1, \ldots, i_n \in B$, the product $s_{i_1} \cdots s_{i_n}$ of generators of
the Artin monoid of $M$ has length $n$. -/
@[simp]
theorem length_prod_map_of (w : List B) : length (w.map (of M)).prod = w.length := by
  induction w with
  | nil => simp
  | cons i w ih => simp [ih, add_comm]

/-- **Splitting off a first generator.** Let $M$ be a Coxeter matrix over an index type $B$. For
every element $x \neq 1$ of the Artin monoid of $M$ there are $i \in B$ and an element $y$ of the
monoid with $x = s_i y$. -/
theorem exists_of_mul_eq {x : M.ArtinMonoid} (hx : x ≠ 1) : ∃ i y, of M i * y = x := by
  obtain ⟨w, rfl⟩ := exists_prod_map_of_eq x
  cases w with
  | nil => exact absurd rfl hx
  | cons i w => exact ⟨i, (w.map (of M)).prod, by simp⟩

/-- **Only the identity has length zero.** Let $M$ be a Coxeter matrix. An element of the Artin
monoid of $M$ has length $0$ if and only if it is the identity. -/
theorem length_eq_zero {x : M.ArtinMonoid} : length x = 0 ↔ x = 1 := by
  refine ⟨fun h => by_contra fun hx => ?_, by rintro rfl; exact length_one⟩
  obtain ⟨i, y, rfl⟩ := exists_of_mul_eq hx
  simp at h

end ArtinMonoid

end CoxeterMatrix
