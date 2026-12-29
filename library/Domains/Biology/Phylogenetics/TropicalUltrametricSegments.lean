/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith

/-!
# Tropical line segments in the space of ultrametrics

An equidistant tree on a finite leaf set $X$ is recorded by its pairwise distances $u_{ij}$,
$i \ne j$; these form an ultrametric: for distinct leaves $i, j, k$ the largest of $u_{ij}$,
$u_{ik}$, $u_{jk}$ is attained at least twice. In the tropical projective torus, where vectors
differing by a constant are identified, the tropical line segment between $u$ and $v$ is the set of
coordinatewise maxima $\max(a_1 + u, a_2 + v)$, $a_1, a_2 \in \mathbb R$. The tree topology of an
ultrametric is recorded by its clades: the leaf sets $C$ with $u_{ij} < u_{ik}$ for all distinct
$i, j \in C$ and $k \notin C$.

## Main definitions

* `IsTropicalUltrametric u`: $u$ is symmetric and satisfies the three-point condition on distinct
  leaves; the values on the diagonal are ignored.
* `tropicalSegment u v`: the tropical line segment $\Gamma_{u,v}$.
* `tropicalPolytope U`, `tropicalType U x i j`: the tropical polytope spanned by a family $U$, and
  the type of a point with respect to $U$.
* `IsCladeOn X₀ C u`, `IsClade u C`: $C$ is a clade of the restriction of $u$ to $X_0$, or of $u$.
  The empty set and every single leaf are clades under this definition. The source's description
  of a clade of a tree as the set of all descendant leaves of an internal vertex (§4, proof of
  Theorem 8, step 2) applies to the clades with at least two leaves.

## Main results

* `IsTropicalUltrametric.of_mem_tropicalSegment`: the tropical line segment between two
  ultrametrics consists of ultrametrics.
* `left_mem_tropicalSegment`, `right_mem_tropicalSegment`: it contains its endpoints.
* `IsCladeOn.of_mem_tropicalSegment`: a common clade of the endpoints is a clade of every point.

## Implementation notes

The definitions are not exposed. `isTropicalUltrametric_iff`, `mem_tropicalSegment_iff`,
`mem_tropicalPolytope_iff`, `mem_tropicalType_iff`, `isCladeOn_iff` and `isClade_iff` unfold them
for importing modules.

## References

* [R. Yoshida and S. Cox, *Tree Topologies along a Tropical Line Segment* (§2.1, Definition 2;
  §2.2, Definitions 3 and 4 and Theorem 1; §4, Definitions 8 and 9 and the proof of
  Theorem 8)][yoshidacox2021tropical].
-/

public section

namespace Domains.Biology.Phylogenetics.TropicalUltrametricSegments

variable {X : Type*}

/-- **Ultrametric in the tropical projective torus.** A function $u : X \times X \to \mathbb R$,
read on the pairs of distinct leaves, is an ultrametric when it is symmetric and, for all distinct
leaves $i, j, k$, $u_{ik} \le \max(u_{ij}, u_{jk})$; equivalently, the largest of $u_{ij}$,
$u_{ik}$ and $u_{jk}$ is attained at least twice. The values $u_{ii}$ are ignored and no sign
condition is imposed.

Source: [R. Yoshida and S. Cox, *Tree Topologies along a Tropical Line Segment* (§2.2,
Definition 3 and Theorem 1)][yoshidacox2021tropical]. -/
def IsTropicalUltrametric (u : X → X → ℝ) : Prop :=
  (∀ i j, u i j = u j i) ∧
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → u i k ≤ max (u i j) (u j k)

-- Unfolds `IsTropicalUltrametric`.
theorem isTropicalUltrametric_iff {u : X → X → ℝ} :
    IsTropicalUltrametric u ↔ (∀ i j, u i j = u j i) ∧
      ∀ i j k, i ≠ j → j ≠ k → i ≠ k → u i k ≤ max (u i j) (u j k) :=
  Iff.rfl

/-- **Tropical line segment.** For $u, v : X \times X \to \mathbb R$, the tropical line segment
$\Gamma_{u,v} = \{a_1 \odot u \oplus a_2 \odot v : a_1, a_2 \in \mathbb R\}$ in max-plus arithmetic:
the set of the coordinatewise maxima $\max(a_1 + u, a_2 + v)$.

Source: [R. Yoshida and S. Cox, *Tree Topologies along a Tropical Line Segment* (§2.1,
Definition 2)][yoshidacox2021tropical]. -/
def tropicalSegment (u v : X → X → ℝ) : Set (X → X → ℝ) :=
  Set.range fun a : ℝ × ℝ => fun i j => max (a.1 + u i j) (a.2 + v i j)

-- Unfolds `tropicalSegment`.
theorem mem_tropicalSegment_iff {u v w : X → X → ℝ} :
    w ∈ tropicalSegment u v ↔ ∃ a b : ℝ, (fun i j => max (a + u i j) (b + v i j)) = w := by
  rw [tropicalSegment, Set.mem_range, Prod.exists]

/-- **Tropical polytope.** For a family $U = (U_l)_{l \in \iota}$ of functions
$X \times X \to \mathbb R$, the tropical polytope $\operatorname{tconv}(U)$ spanned by $U$ in
max-plus arithmetic: the set of the $x : X \times X \to \mathbb R$ such that, for some reals
$a_l$, $x_{ij} = \max_l (a_l + (U_l)_{ij})$, the maximum being attained, for every pair of
distinct leaves $i \ne j$. The values $x_{ii}$ are ignored.

Source: [R. Yoshida and S. Cox, *Tree Topologies along a Tropical Line Segment* (§2.1,
Definition 2)][yoshidacox2021tropical], which defines it for a finite set of points. -/
def tropicalPolytope {ι : Type*} (U : ι → X → X → ℝ) : Set (X → X → ℝ) :=
  {x | ∃ a : ι → ℝ, ∀ i j, i ≠ j → (∀ l, a l + U l i j ≤ x i j) ∧ ∃ l, a l + U l i j = x i j}

-- Unfolds `tropicalPolytope`.
theorem mem_tropicalPolytope_iff {ι : Type*} {U : ι → X → X → ℝ} {x : X → X → ℝ} :
    x ∈ tropicalPolytope U ↔
      ∃ a : ι → ℝ, ∀ i j, i ≠ j → (∀ l, a l + U l i j ≤ x i j) ∧ ∃ l, a l + U l i j = x i j :=
  Iff.rfl

/-- **Type of a point with respect to a family.** For a family $U = (U_l)_{l \in \iota}$ of
functions $X \times X \to \mathbb R$, a point $x : X \times X \to \mathbb R$ and a pair of
distinct leaves $(i, j)$, the set $Q_{ij}$ of the indices $l$ for which $(U_l)_{ij} - x_{ij}$ is
the largest of the values $(U_l)_{i'j'} - x_{i'j'}$ over the pairs of distinct leaves
$(i', j')$. The type of $x$ is the family $(Q_{ij})_{i \ne j}$; for a finite family $U$ on a finite
set of leaves, the points of the tropical polytope spanned by $U$ with a common type form a
(relatively open) cell of it. The definition also accepts $i = j$; the type uses only the pairs of
distinct leaves.

Source: [R. Yoshida and S. Cox, *Tree Topologies along a Tropical Line Segment* (§2.2,
Definition 4)][yoshidacox2021tropical], which defines it for a finite set of points. -/
def tropicalType {ι : Type*} (U : ι → X → X → ℝ) (x : X → X → ℝ) (i j : X) : Set ι :=
  {l | ∀ i' j', i' ≠ j' → U l i' j' - x i' j' ≤ U l i j - x i j}

-- Unfolds `tropicalType`.
theorem mem_tropicalType_iff {ι : Type*} {U : ι → X → X → ℝ} {x : X → X → ℝ} {i j : X} {l : ι} :
    l ∈ tropicalType U x i j ↔ ∀ i' j', i' ≠ j' → U l i' j' - x i' j' ≤ U l i j - x i j :=
  Iff.rfl

/-- **Clade of the restriction to a leaf set.** For a leaf set $X_0$ and
$u : X \times X \to \mathbb R$, a finite set $C \subseteq X_0$ is a clade of the restriction of
$u$ to $X_0$ when $u_{ij} < u_{ik}$ for all distinct $i, j \in C$ and all $k \in X_0 \setminus C$.
The definition counts every subset of $X_0$ with at most one leaf, the empty set included, as a
clade.

Source: [R. Yoshida and S. Cox, *Tree Topologies along a Tropical Line Segment* (§4,
Definitions 8 and 9 and the proof of Theorem 8, step 2)][yoshidacox2021tropical]. -/
def IsCladeOn (X₀ C : Finset X) (u : X → X → ℝ) : Prop :=
  C ⊆ X₀ ∧ ∀ i ∈ C, ∀ j ∈ C, i ≠ j → ∀ k ∈ X₀, k ∉ C → u i j < u i k

-- Unfolds `IsCladeOn`.
theorem isCladeOn_iff {X₀ C : Finset X} {u : X → X → ℝ} :
    IsCladeOn X₀ C u ↔ C ⊆ X₀ ∧ ∀ i ∈ C, ∀ j ∈ C, i ≠ j → ∀ k ∈ X₀, k ∉ C → u i j < u i k :=
  Iff.rfl

/-- **Clade.** For a finite leaf set $X$ and $u : X \times X \to \mathbb R$, a set $C$ of leaves
is a clade of $u$ when $u_{ij} < u_{ik}$ for all distinct $i, j \in C$ and all $k \notin C$; the
tree topology of $u$ is its set of clades. The definition counts the empty set and every single
leaf as clades; the source's description of a clade as the set of all descendant leaves of an
internal vertex applies to the clades with at least two leaves.

Source: [R. Yoshida and S. Cox, *Tree Topologies along a Tropical Line Segment* (§4,
Definition 9 and the proof of Theorem 8, step 2)][yoshidacox2021tropical]. -/
def IsClade [Fintype X] (u : X → X → ℝ) (C : Finset X) : Prop :=
  IsCladeOn Finset.univ C u

-- Unfolds `IsClade`.
theorem isClade_iff [Fintype X] {u : X → X → ℝ} {C : Finset X} :
    IsClade u C ↔ IsCladeOn Finset.univ C u :=
  Iff.rfl

/-- **Tropical line segments stay among ultrametrics.** If $u$ and $v$ are ultrametrics, so is
every point $\max(a_1 + u, a_2 + v)$ of the tropical line segment $\Gamma_{u,v}$.

Source: [R. Yoshida and S. Cox, *Tree Topologies along a Tropical Line Segment* (§2.2, after
Theorem 1)][yoshidacox2021tropical]; the proof is derived here. -/
theorem IsTropicalUltrametric.of_mem_tropicalSegment {u v w : X → X → ℝ}
    (hu : IsTropicalUltrametric u) (hv : IsTropicalUltrametric v) (hw : w ∈ tropicalSegment u v) :
    IsTropicalUltrametric w := by
  obtain ⟨⟨a, b⟩, rfl⟩ := hw
  refine ⟨fun i j => by simp only [hu.1 i j, hv.1 i j], fun i j k hij hjk hik => ?_⟩
  have h1 := hu.2 i j k hij hjk hik
  have h2 := hv.2 i j k hij hjk hik
  dsimp only
  refine max_le ?_ ?_
  · rcases le_max_iff.1 h1 with h | h
    · exact le_max_of_le_left (le_max_of_le_left (by linarith))
    · exact le_max_of_le_right (le_max_of_le_left (by linarith))
  · rcases le_max_iff.1 h2 with h | h
    · exact le_max_of_le_left (le_max_of_le_right (by linarith))
    · exact le_max_of_le_right (le_max_of_le_right (by linarith))

/-- **The left endpoint lies on the tropical line segment.** For $u, v : X \times X \to \mathbb R$
on a finite leaf set, $u \in \Gamma_{u,v}$.

Source: [R. Yoshida and S. Cox, *Tree Topologies along a Tropical Line Segment* (§2.1,
Definition 2)][yoshidacox2021tropical]; the proof is derived here. -/
theorem left_mem_tropicalSegment [Finite X] (u v : X → X → ℝ) : u ∈ tropicalSegment u v := by
  obtain ⟨c, hc⟩ := (Set.finite_range fun p : X × X => v p.1 p.2 - u p.1 p.2).bddAbove
  refine ⟨(0, -c), funext fun i => funext fun j => ?_⟩
  have h : v i j - u i j ≤ c := hc ⟨(i, j), rfl⟩
  dsimp only
  rw [max_eq_left (by linarith), zero_add]

/-- **The right endpoint lies on the tropical line segment.** For $u, v : X \times X \to \mathbb R$
on a finite leaf set, $v \in \Gamma_{u,v}$.

Source: [R. Yoshida and S. Cox, *Tree Topologies along a Tropical Line Segment* (§2.1,
Definition 2)][yoshidacox2021tropical]; the proof is derived here. -/
theorem right_mem_tropicalSegment [Finite X] (u v : X → X → ℝ) : v ∈ tropicalSegment u v := by
  obtain ⟨c, hc⟩ := (Set.finite_range fun p : X × X => u p.1 p.2 - v p.1 p.2).bddAbove
  refine ⟨(-c, 0), funext fun i => funext fun j => ?_⟩
  have h : u i j - v i j ≤ c := hc ⟨(i, j), rfl⟩
  dsimp only
  rw [max_eq_right (by linarith), zero_add]

/-- **Common clades persist along the segment.** If $C$ is a clade of the restrictions of both
$u$ and $v$ to a leaf set $X_0$, then $C$ is a clade of the restriction to $X_0$ of every point
$\max(a_1 + u, a_2 + v)$ of $\Gamma_{u,v}$.

Source: [R. Yoshida and S. Cox, *Tree Topologies along a Tropical Line Segment* (§4, proof of
Theorem 8, step 2)][yoshidacox2021tropical], which argues it for the ultrametrics of two
equidistant trees and a clade of the whole leaf set; the proof is derived here. -/
theorem IsCladeOn.of_mem_tropicalSegment {X₀ C : Finset X} {u v w : X → X → ℝ}
    (hu : IsCladeOn X₀ C u) (hv : IsCladeOn X₀ C v) (hw : w ∈ tropicalSegment u v) :
    IsCladeOn X₀ C w := by
  obtain ⟨⟨a, b⟩, rfl⟩ := hw
  refine ⟨hu.1, fun i hi j hj hij k hk hkC => ?_⟩
  have h1 := hu.2 i hi j hj hij k hk hkC
  have h2 := hv.2 i hi j hj hij k hk hkC
  dsimp only
  exact max_lt (lt_max_of_lt_left (by linarith)) (lt_max_of_lt_right (by linarith))

end Domains.Biology.Phylogenetics.TropicalUltrametricSegments
