/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

/-!
# Left-right Cayley expander codes

This file defines the objects of the construction of good locally testable codes of Dinur, Evra,
Livne, Lubotzky and Mozes: labelled symmetric generating families and their expansion, the squares
of the left-right Cayley complex, the tensor code, relative distance and agreement testability of
a base code, the left-right Cayley expander code, the distance from a word to it, and the number
of vertices at which the vertex test rejects a word. The rate and distance of the code are proved
in `MathlibExt/Combinatorics/Coding/GoodLTC/RateDistance.lean`, and its local testability in
`MathlibExt/Combinatorics/Coding/GoodLTC/Testability.lean`.

A *labelled symmetric generating family* of a finite group `G` is a family `gen : Fin r → G` of
non-identity elements, together with a fixed-point-free involution `invLabel` of the labels such
that `gen (invLabel i) = (gen i)⁻¹`; the elements need not generate `G`. This differs from the
symmetric subsets of the source in two ways: elements may repeat, and an element of order two must
occur under two labels. The left-right Cayley complex of `G` with this family on both sides (as in
the source's construction `Cay²(A; G; A)`) has vertex set `G`; its squares are the classes of rooted
squares `(g, i, j)`, with corners `g`, `gen i * g`, `g * gen j` and `gen i * g * gen j`, under
re-rooting at a left or a right neighbor (which replaces the label crossed by its inverse label). No
total no-conjugacy condition is imposed, so the corners of a square need not be distinct. This is
why the squares are not taken from `MathlibExt.LeftRightCayleyComplex`, whose structure requires
total no-conjugacy: that condition fails whenever the two generating sets coincide (take the vertex
`1`).

For a binary code `C` of length `r`, the *left-right Cayley expander code* consists of the
functions on squares whose local view at every vertex `g`, the `r × r` array
`(i, j) ↦ f [g, i, j]`, lies in the tensor code `C ⊗ C`.

## References

* I. Dinur, S. Evra, R. Livne, A. Lubotzky and S. Mozes, *Good locally testable codes*,
  arXiv:2207.11929 (journal version of *Locally testable codes with constant rate, distance, and
  locality*, STOC 2022), Definitions 2.1, 3.2, 3.6 and 4.3.
-/

namespace MathlibExt.Combinatorics.GoodLTC

open Finset

/-- **Labelled symmetric generating family.** For a group $G$ and $r \in \mathbb{N}$, a family
$(g_i)_{i < r}$ of elements of $G$ different from the identity, together with an involution $\iota$
of $\{0, \dots, r - 1\}$ without fixed points such that $g_{\iota(i)} = g_i^{-1}$ for every $i$.
Repetitions among the $g_i$ are allowed, and the $g_i$ need not generate $G$.

Source: after the symmetric subsets of Definition 2.1 of I. Dinur, S. Evra, R. Livne, A. Lubotzky
and S. Mozes, *Good locally testable codes*, arXiv:2207.11929v1. -/
structure SymmGen (G : Type*) [Group G] (r : ℕ) where
  /-- The element $g_i$ of $G$ carried by the label $i$. -/
  gen : Fin r → G
  /-- The involution $\iota$ of the labels, with $g_{\iota(i)} = g_i^{-1}$. -/
  invLabel : Fin r → Fin r
  invLabel_invLabel : ∀ i, invLabel (invLabel i) = i
  invLabel_ne : ∀ i, invLabel i ≠ i
  gen_invLabel : ∀ i, gen (invLabel i) = (gen i)⁻¹
  gen_ne_one : ∀ i, gen i ≠ 1

namespace SymmGen

variable {G : Type*} [Group G] {r : ℕ} (S : SymmGen G r)

/-- **Two-sided normalized spectral expansion.** For a finite group $G$, a labelled symmetric
generating family $(g_i)_{i < r}$ of $G$ and $\lambda \in \mathbb{R}$, the family is a
$\lambda$-expander if
$\sum_{g \in G} \bigl(\sum_{i < r} f(g_i g)\bigr)^2 \le (\lambda r)^2 \sum_{g \in G} f(g)^2$ for
every $f : G \to \mathbb{R}$ with $\sum_{g \in G} f(g) = 0$.

Source: a two-sided form of Definitions 2.7 and 2.8 of I. Dinur, S. Evra, R. Livne, A. Lubotzky and
S. Mozes, *Good locally testable codes*, arXiv:2207.11929v1. -/
def IsExpander [Fintype G] (lam : ℝ) : Prop :=
  ∀ f : G → ℝ, ∑ g, f g = 0 →
    ∑ g, (∑ i, f (S.gen i * g)) ^ 2 ≤ (lam * r) ^ 2 * ∑ g, f g ^ 2

variable {S} in
/-- **Monotonicity of expansion.** Let $G$ be a finite group, $(g_i)_{i < r}$ a labelled symmetric
generating family of $G$ and $0 \le \lambda \le \lambda'$. If the family is a $\lambda$-expander,
it is a $\lambda'$-expander. -/
theorem IsExpander.mono [Fintype G] {lam lam' : ℝ} (h : S.IsExpander lam) (h0 : 0 ≤ lam)
    (hle : lam ≤ lam') : S.IsExpander lam' := by
  intro f hf
  refine (h f hf).trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
  have : 0 ≤ lam * r := mul_nonneg h0 r.cast_nonneg
  gcongr

/-- **Re-rooting at the left neighbor.** For a group $G$ and a labelled symmetric generating family
$(g_i)_{i < r}$ of $G$ with involution $\iota$ of the labels, the map
$(g, i, j) \mapsto (g_i g, \iota(i), j)$ on $G \times \{0, \dots, r - 1\}^2$. -/
def flipL (s : G × Fin r × Fin r) : G × Fin r × Fin r :=
  (S.gen s.2.1 * s.1, S.invLabel s.2.1, s.2.2)

/-- **Re-rooting at the right neighbor.** For a group $G$ and a labelled symmetric generating family
$(g_i)_{i < r}$ of $G$ with involution $\iota$ of the labels, the map
$(g, i, j) \mapsto (g g_j, i, \iota(j))$ on $G \times \{0, \dots, r - 1\}^2$. -/
def flipR (s : G × Fin r × Fin r) : G × Fin r × Fin r :=
  (s.1 * S.gen s.2.2, s.2.1, S.invLabel s.2.2)

@[simp] theorem flipL_flipL (s : G × Fin r × Fin r) : S.flipL (S.flipL s) = s := by
  obtain ⟨g, i, j⟩ := s
  simp [flipL, S.invLabel_invLabel, S.gen_invLabel, ← mul_assoc]

@[simp] theorem flipR_flipR (s : G × Fin r × Fin r) : S.flipR (S.flipR s) = s := by
  obtain ⟨g, i, j⟩ := s
  simp [flipR, S.invLabel_invLabel, S.gen_invLabel, mul_assoc]

theorem flipL_flipR (s : G × Fin r × Fin r) : S.flipL (S.flipR s) = S.flipR (S.flipL s) := by
  obtain ⟨g, i, j⟩ := s
  simp [flipL, flipR, mul_assoc]

/-- **Equivalence of rooted squares.** For a group $G$ and a labelled symmetric generating family
$(g_i)_{i < r}$ of $G$ with involution $\iota$ of the labels, the equivalence relation on
$G \times \{0, \dots, r - 1\}^2$ under which the triples equivalent to $(g, i, j)$ are exactly
$(g, i, j)$, $(g_i g, \iota(i), j)$, $(g g_j, i, \iota(j))$ and
$(g_i g g_j, \iota(i), \iota(j))$. -/
def squareSetoid : Setoid (G × Fin r × Fin r) where
  r s t := t = s ∨ t = S.flipL s ∨ t = S.flipR s ∨ t = S.flipL (S.flipR s)
  iseqv := by
    refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
    · intro s t h
      rcases h with rfl | rfl | rfl | rfl <;>
        simp [flipL_flipR]
    · intro s t u h₁ h₂
      rcases h₁ with rfl | rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl | rfl <;>
        simp [flipL_flipR]

/-- **Squares of the left-right Cayley complex.** For a group $G$ and a labelled symmetric
generating family $(g_i)_{i < r}$ of $G$ with involution $\iota$ of the labels, the squares are the
classes of triples $(g, i, j) \in G \times \{0, \dots, r - 1\}^2$ under the equivalence that
identifies $(g, i, j)$ with $(g_i g, \iota(i), j)$, $(g g_j, i, \iota(j))$ and
$(g_i g g_j, \iota(i), \iota(j))$. The class $[g, i, j]$ of $(g, i, j)$ is the square with corners
$g$, $g_i g$, $g g_j$ and $g_i g g_j$; the corners need not be distinct.

Source: after the squares of Definition 2.1 of I. Dinur, S. Evra, R. Livne, A. Lubotzky and
S. Mozes, *Good locally testable codes*, arXiv:2207.11929v1, with the same family on both sides. -/
def Square := Quotient S.squareSetoid

noncomputable instance [Fintype G] : Fintype S.Square := by
  classical
  exact Quotient.fintype _

/-- **Square of a rooted triple.** For a group $G$, a labelled symmetric generating family
$(g_i)_{i < r}$ of $G$, $g \in G$ and labels $i, j < r$, the square $[g, i, j]$ of the left-right
Cayley complex: the class of $(g, i, j)$. -/
def mkSquare (g : G) (i j : Fin r) : S.Square :=
  Quotient.mk S.squareSetoid (g, i, j)

/-- **Local view at a vertex.** For a group $G$, a labelled symmetric generating family
$(g_i)_{i < r}$ of $G$, a function $f$ from the squares of the left-right Cayley complex to a set
$A$ and $g \in G$, the $r \times r$ array $(i, j) \mapsto f([g, i, j])$ over $A$, where $[g, i, j]$
is the square with corners $g$, $g_i g$, $g g_j$ and $g_i g g_j$. -/
def localView {α : Type*} (f : S.Square → α) (g : G) : Fin r → Fin r → α :=
  fun i j => f (S.mkSquare g i j)

end SymmGen

/-- **Membership in the tensor code.** An $r \times r$ array $w = (w_{ij})$ over $\mathbb{F}_2$ lies
in the tensor code $C \otimes C$ of a linear code $C \subseteq \mathbb{F}_2^r$ if every row
$(w_{ij})_{j < r}$ and every column $(w_{ij})_{i < r}$ of $w$ lies in $C$. -/
def InTensor {r : ℕ} (C : Submodule (ZMod 2) (Fin r → ZMod 2)) (w : Fin r → Fin r → ZMod 2) :
    Prop :=
  (∀ i, w i ∈ C) ∧ ∀ j, (fun i => w i j) ∈ C

/-- **Lower bound on the relative distance.** A linear code $C \subseteq \mathbb{F}_2^r$ has
relative distance at least $\delta \in \mathbb{R}$ if every nonzero codeword of $C$ has Hamming
weight at least $\delta r$. The zero code satisfies this for every $\delta$. -/
def RelDistAtLeast {r : ℕ} (C : Submodule (ZMod 2) (Fin r → ZMod 2)) (δ : ℝ) : Prop :=
  ∀ c ∈ C, c ≠ 0 → δ * r ≤ hammingNorm c

/-- **Agreement testability.** A linear code $C \subseteq \mathbb{F}_2^r$ is agreement testable
with constant $\sigma \in \mathbb{R}$ if for all $r \times r$ arrays $f$ and $h$ over $\mathbb{F}_2$
such that every row of $f$ and every column of $h$ lies in $C$, there is an array $w$ whose rows and
columns all lie in $C$ with $\sigma r (a + b) \le e$, where $a$ is the number of rows in which $f$
and $w$ differ, $b$ the number of columns in which $h$ and $w$ differ, and $e$ the number of
positions in which $f$ and $h$ differ.

Source: after the agreement testability parameter of Definition 3.6 of I. Dinur, S. Evra, R. Livne,
A. Lubotzky and S. Mozes, *Good locally testable codes*, arXiv:2207.11929v1. -/
def AgreementTestable {r : ℕ} (C : Submodule (ZMod 2) (Fin r → ZMod 2)) (σ : ℝ) : Prop :=
  ∀ f h : Fin r → Fin r → ZMod 2, (∀ i, f i ∈ C) → (∀ j, (fun i => h i j) ∈ C) →
    ∃ w, InTensor C w ∧
      σ * r * (((univ.filter fun i => f i ≠ w i).card : ℝ) +
          (univ.filter fun j => (fun i => h i j) ≠ (fun i => w i j)).card) ≤
        (univ.filter fun p : Fin r × Fin r => f p.1 p.2 ≠ h p.1 p.2).card

namespace SymmGen

variable {G : Type*} [Group G] {r : ℕ} (S : SymmGen G r)

/-- **Left-right Cayley expander code.** For a group $G$, a labelled symmetric generating family
$(g_i)_{i < r}$ of $G$ and a linear code $C \subseteq \mathbb{F}_2^r$, the code of all functions $f$
from the squares of the left-right Cayley complex to $\mathbb{F}_2$ such that, for every $g \in G$,
every row and every column of the local view $(i, j) \mapsto f([g, i, j])$ lies in $C$, where
$[g, i, j]$ is the square with corners $g$, $g_i g$, $g g_j$ and $g_i g g_j$.

Source: Definition 3.2 of I. Dinur, S. Evra, R. Livne, A. Lubotzky and S. Mozes, *Good locally
testable codes*, arXiv:2207.11929v1, with the same family on both sides. -/
def squareCode (C : Submodule (ZMod 2) (Fin r → ZMod 2)) :
    Submodule (ZMod 2) (S.Square → ZMod 2) where
  carrier := {f | ∀ g, InTensor C (S.localView f g)}
  zero_mem' := fun _ => ⟨fun _ => C.zero_mem, fun _ => C.zero_mem⟩
  add_mem' := fun hf hh g =>
    ⟨fun i => C.add_mem ((hf g).1 i) ((hh g).1 i),
      fun j => C.add_mem ((hf g).2 j) ((hh g).2 j)⟩
  smul_mem' := fun c _ hf g =>
    ⟨fun i => C.smul_mem c ((hf g).1 i), fun j => C.smul_mem c ((hf g).2 j)⟩

theorem mem_squareCode_iff (C : Submodule (ZMod 2) (Fin r → ZMod 2)) (f : S.Square → ZMod 2) :
    f ∈ S.squareCode C ↔ ∀ g, InTensor C (S.localView f g) :=
  Iff.rfl

variable [Fintype G]

/-- **Distance to a code on the squares.** For a finite group $G$, a labelled symmetric generating
family $(g_i)_{i < r}$ of $G$, a linear code $D$ of functions from the squares of the left-right
Cayley complex to $\mathbb{F}_2$ and such a function $f$, the Hamming distance from $f$ to $D$: the
least number of squares on which $f$ differs from a codeword of $D$. -/
noncomputable def distToCode (D : Submodule (ZMod 2) (S.Square → ZMod 2))
    (f : S.Square → ZMod 2) : ℕ :=
  sInf {d | ∃ c ∈ D, hammingNorm (f - c) = d}

open Classical in
/-- **Rejections of the vertex tester.** For a finite group $G$, a labelled symmetric generating
family $(g_i)_{i < r}$ of $G$, a linear code $C \subseteq \mathbb{F}_2^r$ and a function $f$ from
the squares of the left-right Cayley complex to $\mathbb{F}_2$, the number of $g \in G$ whose local
view $(i, j) \mapsto f([g, i, j])$ has a row or a column outside $C$.

Source: after the vertex tester of Definition 4.3 of I. Dinur, S. Evra, R. Livne, A. Lubotzky and
S. Mozes, *Good locally testable codes*, arXiv:2207.11929v1. -/
noncomputable def rejectCount (C : Submodule (ZMod 2) (Fin r → ZMod 2))
    (f : S.Square → ZMod 2) : ℕ :=
  (univ.filter fun g => ¬ InTensor C (S.localView f g)).card

end SymmGen

end MathlibExt.Combinatorics.GoodLTC

end
