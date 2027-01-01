/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Admissible triangle divisions

Six points span twenty triangles, their three-element subsets. An admissible triangle division
splits the triangles into two classes of ten in which disjoint triangles fall into different
classes and every tetrahedron, a four-element subset, has two of its triangles in each class.
Howard, Millson, Snowden and Vakil use these divisions to describe the outer automorphism of the
symmetric group on six letters.

## Main definitions

* `MathlibExt.GroupTheory.admissibleTriangleDivisions`: the set of admissible triangle divisions
  of the points `1, …, 6`, as unordered pairs of sets of triangles.

## Basic properties

* `mem_admissibleTriangleDivisions`: the unordered pair of two sets of triangles is an admissible
  triangle division exactly when the two sets satisfy the defining conditions.

## Implementation notes

The six points are the natural numbers `1, …, 6`, the finite set `Finset.Icc 1 6`. Triangles and
tetrahedra are finite sets of natural numbers, a set of triangles is a `Finset` of them, and an
unordered pair is an element of `Sym2`.

## References

* [B. Howard, J. Millson, A. Snowden and R. Vakil,
  *A description of the outer automorphism of $S_6$, and the invariants of six points in
  projective space* (§1.2)][howard2007outer] (not read; unverified)
-/

@[expose] public section

namespace MathlibExt.GroupTheory

/-- **Admissible triangle divisions.** Let $X = \{1, \dots, 6\}$. A *triangle* on $X$ is a
three-element subset of $X$, and a *tetrahedron* on $X$ is a four-element subset of $X$. An
*admissible triangle division* is an unordered pair $\{C_0, C_1\}$ of disjoint sets of triangles
on $X$ such that each $C_i$ has ten elements, $C_0 \cup C_1$ is the set of all triangles on $X$,
any two disjoint triangles lie in different sets $C_i$, and every tetrahedron $Y$ has exactly two
of its triangles in $C_0$ and two in $C_1$. This is the set $\mathcal C$ of admissible triangle
divisions.

Source: as defined on the repository page *Admissible triangle divisions*
(`admissible-triangle-divisions.md` under
`graph/roadmap/GroupTheory/automorphisms/automorphism-groups/elementary-examples-and-holomorphs`),
which credits [B. Howard, J. Millson, A. Snowden and R. Vakil, *A description of the outer
automorphism of $S_6$, and the invariants of six points in projective space*
(§1.2)][howard2007outer] (not read; unverified). -/
def admissibleTriangleDivisions : Set (Sym2 (Finset (Finset ℕ))) :=
  {D | ∃ C₀ C₁ : Finset (Finset ℕ), D = s(C₀, C₁) ∧ Disjoint C₀ C₁ ∧ C₀.card = 10 ∧
    C₁.card = 10 ∧ C₀ ∪ C₁ = (Finset.Icc 1 6).powersetCard 3 ∧
    (∀ s ∈ (Finset.Icc 1 6).powersetCard 3, ∀ t ∈ (Finset.Icc 1 6).powersetCard 3,
      Disjoint s t → s ∈ C₀ ∧ t ∈ C₁ ∨ s ∈ C₁ ∧ t ∈ C₀) ∧
    ∀ Y ∈ (Finset.Icc 1 6).powersetCard 4,
      ((Y.powersetCard 3).filter (· ∈ C₀)).card = 2 ∧
        ((Y.powersetCard 3).filter (· ∈ C₁)).card = 2}

-- The unordered pair `s(C₀, C₁)` is an admissible triangle division exactly when `C₀, C₁` satisfy
-- the defining conditions; these are symmetric in the two sets.
theorem mem_admissibleTriangleDivisions {C₀ C₁ : Finset (Finset ℕ)} :
    s(C₀, C₁) ∈ admissibleTriangleDivisions ↔ Disjoint C₀ C₁ ∧ C₀.card = 10 ∧ C₁.card = 10 ∧
      C₀ ∪ C₁ = (Finset.Icc 1 6).powersetCard 3 ∧
      (∀ s ∈ (Finset.Icc 1 6).powersetCard 3, ∀ t ∈ (Finset.Icc 1 6).powersetCard 3,
        Disjoint s t → s ∈ C₀ ∧ t ∈ C₁ ∨ s ∈ C₁ ∧ t ∈ C₀) ∧
      ∀ Y ∈ (Finset.Icc 1 6).powersetCard 4,
        ((Y.powersetCard 3).filter (· ∈ C₀)).card = 2 ∧
          ((Y.powersetCard 3).filter (· ∈ C₁)).card = 2 := by
  refine ⟨fun ⟨A, B, h, hd, hA, hB, hu, hdisj, htet⟩ => ?_, fun h => ⟨C₀, C₁, rfl, h⟩⟩
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hd, hA, hB, hu, hdisj, htet⟩
  · refine ⟨hd.symm, hB, hA, by rwa [Finset.union_comm] at hu, ?_, fun Y hY => (htet Y hY).symm⟩
    exact fun s hs t ht hst => (hdisj s hs t ht hst).symm

end MathlibExt.GroupTheory
