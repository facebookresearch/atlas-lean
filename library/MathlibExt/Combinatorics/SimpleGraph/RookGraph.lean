/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Rook graphs

The rook graph on an `n × m` board has the cells as vertices, with
distinct cells adjacent when they share a row or a column.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import MathlibExt.Combinatorics.SimpleGraph.Domination

@[expose] public section

namespace SimpleGraph

/-- **Rook graph.** For natural numbers $n$ and $m$, the rook graph on the $n \times m$ board is the
simple graph whose vertices are the cells $(i, j)$ with $0 \le i < n$ and $0 \le j < m$, in which
two cells are adjacent if and only if they are distinct and lie in the same row (same $i$) or the
same column (same $j$). -/
def rookGraph (n m : ℕ) : SimpleGraph (Fin n × Fin m) where
  Adj x y := x ≠ y ∧ (x.1 = y.1 ∨ x.2 = y.2)
  symm := ⟨by
    rintro x y ⟨hxy, h | h⟩
    · exact ⟨hxy.symm, Or.inl h.symm⟩
    · exact ⟨hxy.symm, Or.inr h.symm⟩⟩
  loopless := ⟨by
    intro x hx
    exact hx.1 rfl⟩

@[simp]
theorem rookGraph_adj {n m : ℕ} {x y : Fin n × Fin m} :
    (rookGraph n m).Adj x y ↔ x ≠ y ∧ (x.1 = y.1 ∨ x.2 = y.2) :=
  Iff.rfl

/-- **Dominating sets of the rook graph.** For natural numbers $n$ and $m$, a finite set $S$ of
cells of the $n \times m$ board dominates the rook graph on that board if and only if for every
cell $(i, j)$, some cell of $S$ lies in row $i$ or some cell of $S$ lies in column $j$. -/
theorem rookGraph_isDominating_iff {n m : ℕ}
    {s : Finset (Fin n × Fin m)} :
    (rookGraph n m).IsDominating ↑s ↔
      ∀ i : Fin n, ∀ j : Fin m,
        (∃ j' : Fin m, (i, j') ∈ s) ∨ ∃ i' : Fin n, (i', j) ∈ s := by
  constructor
  · intro h i j
    rcases h (i, j) with hmem | ⟨u, hu, hadj⟩
    · exact Or.inl ⟨j, Finset.mem_coe.mp hmem⟩
    · rcases hadj.2 with hrow | hcol
      · refine Or.inl ⟨u.2, ?_⟩
        have hu' : u ∈ s := Finset.mem_coe.mp hu
        have : (i, u.2) = u := Prod.ext hrow.symm rfl
        rwa [this]
      · refine Or.inr ⟨u.1, ?_⟩
        have hu' : u ∈ s := Finset.mem_coe.mp hu
        have : (u.1, j) = u := Prod.ext rfl hcol.symm
        rwa [this]
  · intro h v
    obtain ⟨i, j⟩ := v
    rcases h i j with ⟨j', hj'⟩ | ⟨i', hi'⟩
    · by_cases hEq : j' = j
      · subst hEq
        exact Or.inl (Finset.mem_coe.mpr hj')
      · exact Or.inr ⟨(i, j'), Finset.mem_coe.mpr hj',
          ⟨by simp [hEq], Or.inl rfl⟩⟩
    · by_cases hEq : i' = i
      · subst hEq
        exact Or.inl (Finset.mem_coe.mpr hi')
      · exact Or.inr ⟨(i', j), Finset.mem_coe.mpr hi',
          ⟨by simp [hEq], Or.inr rfl⟩⟩

/-- A finset of cells dominates the rook graph exactly when it meets
every row or meets every column. -/
theorem rookGraph_isDominating_iff_or {n m : ℕ}
    {s : Finset (Fin n × Fin m)} :
    (rookGraph n m).IsDominating ↑s ↔
      (∀ i : Fin n, ∃ j : Fin m, (i, j) ∈ s) ∨
        ∀ j : Fin m, ∃ i : Fin n, (i, j) ∈ s := by
  rw [rookGraph_isDominating_iff]
  constructor
  · intro h
    by_contra hne
    obtain ⟨i, hi⟩ := not_forall.1 (not_or.1 hne).1
    obtain ⟨j, hj⟩ := not_forall.1 (not_or.1 hne).2
    rcases h i j with ⟨j', hj'⟩ | ⟨i', hi'⟩
    · exact hi ⟨j', hj'⟩
    · exact hj ⟨i', hi'⟩
  · rintro (h | h) i j
    · exact Or.inl (h i)
    · exact Or.inr (h j)

instance rookGraph_decidableIsDominating {n m : ℕ}
    (s : Finset (Fin n × Fin m)) :
    Decidable ((rookGraph n m).IsDominating ↑s) :=
  decidable_of_iff' _ rookGraph_isDominating_iff

end SimpleGraph

namespace MetaMathlibExt

instance (n m : ℕ) : DecidableRel (SimpleGraph.rookGraph n m).Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ _))

end MetaMathlibExt
