/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.FunctionalDependencies
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Repairs under functional dependencies

A relation that violates a set `F` of functional dependencies can be repaired by deleting tuples.
A **repair** of a relation `r` is a subset of `r` that satisfies `F` and is contained in no
larger such subset (`IsFDRepair`). Two tuples **conflict** when some dependency `X → Y` of `F`
sees them agree on `X` and differ on `Y` (`FDConflict`), and the **conflict graph**
`fdConflictGraph F` joins conflicting tuples.

* `satisfies_iff_isIndepSet`: a set of tuples satisfies `F` exactly when it is an independent set
  of the conflict graph.
* `isFDRepair_iff`: the repairs of `r` are exactly the independent sets of the conflict graph
  that are subsets of `r` and are contained in no larger independent subset of `r`.

## References

* [M. Arenas, L. Bertossi, J. Chomicki, X. He, V. Raghavan and J. Spinrad, *Scalar aggregation
  in inconsistent databases*, Theoretical Computer Science 296 (2003), 405–434
  (§2.1, p. 408, and §2.3, Definition 8 and Proposition 1, pp. 412–413)][arenas2003scalar]
-/

@[expose] public section

namespace Cslib.Databases

variable {A V : Type*}

/-- **Conflicting tuples.** Let $A$ be a type of attributes, $V$ a type of values and $F$ a
finite set of functional dependencies over $A$. Two tuples $t, u \colon A \to V$ conflict under
$F$ when some dependency $X \to Y$ of $F$ has $t(a) = u(a)$ for every $a \in X$ and
$t(b) \neq u(b)$ for some $b \in Y$.

Source: derived here, as the adjacency of the conflict graph of [M. Arenas, L. Bertossi,
J. Chomicki, X. He, V. Raghavan and J. Spinrad, *Scalar aggregation in inconsistent databases*,
Theoretical Computer Science 296 (2003), 405–434 (§2.3, Definition 8, p. 412)][arenas2003scalar]. -/
def FDConflict (F : Finset (FD A)) (t u : A → V) : Prop :=
  ∃ f ∈ F, (∀ a ∈ f.lhs, t a = u a) ∧ ∃ b ∈ f.rhs, t b ≠ u b

/-- **Conflict graph.** Let $A$ be a type of attributes, $V$ a type of values and $F$ a finite
set of functional dependencies over $A$. The conflict graph of $F$ is the simple graph whose
vertices are all tuples $A \to V$, two distinct tuples being adjacent when they conflict under
$F$: some dependency $X \to Y$ of $F$ has them agree on every attribute of $X$ and differ on some
attribute of $Y$.

Source: [M. Arenas, L. Bertossi, J. Chomicki, X. He, V. Raghavan and J. Spinrad, *Scalar aggregation
in inconsistent databases*, Theoretical Computer Science 296 (2003), 405–434 (§2.3, Definition 8,
p. 412)][arenas2003scalar], whose conflict graph has the tuples of one relation as vertices; the
graph on all tuples is an encoding chosen here. -/
def fdConflictGraph (F : Finset (FD A)) : SimpleGraph (A → V) :=
  SimpleGraph.fromRel (FDConflict F)

/-- **Repair under functional dependencies.** Let $A$ be a type of attributes, $V$ a type of
values, $F$ a finite set of functional dependencies over $A$, and $r$ a relation, a set of
tuples $A \to V$. A subset $S \subseteq r$ is a repair of $r$ under $F$ when $S$ satisfies $F$
and every subset of $r$ that contains $S$ and satisfies $F$ is contained in $S$: $S$ is a
maximal subset of $r$ satisfying $F$.

Source: [M. Arenas, L. Bertossi, J. Chomicki, X. He, V. Raghavan and J. Spinrad, *Scalar aggregation
in inconsistent databases*, Theoretical Computer Science 296 (2003), 405–434 (§2.1,
p. 408)][arenas2003scalar], which defines repairs for general integrity constraints and notes that,
under functional dependencies, they are the maximal subsets of an instance satisfying them. -/
def IsFDRepair (F : Finset (FD A)) (r S : Set (A → V)) : Prop :=
  S ⊆ r ∧ Satisfies S F ∧ ∀ ⦃S'⦄, S ⊆ S' → S' ⊆ r → Satisfies S' F → S' ⊆ S

/-- **Consistency is independence in the conflict graph.** Let $A$ be a type of attributes, $V$
a type of values and $F$ a finite set of functional dependencies over $A$. A set $S$ of tuples
$A \to V$ satisfies $F$ if and only if no two tuples of $S$ are adjacent in the conflict graph
of $F$.

Source: derived here, for the conflict graph of [M. Arenas, L. Bertossi, J. Chomicki, X. He,
V. Raghavan and J. Spinrad, *Scalar aggregation in inconsistent databases*, Theoretical Computer
Science 296 (2003), 405–434 (§2.3, Definition 8, p. 412)][arenas2003scalar]. -/
theorem satisfies_iff_isIndepSet (F : Finset (FD A)) (S : Set (A → V)) :
    Satisfies S F ↔ (fdConflictGraph F).IsIndepSet S := by
  rw [SimpleGraph.isIndepSet_iff]
  constructor
  · intro h t ht u hu _ hadj
    simp only [fdConflictGraph, SimpleGraph.fromRel_adj, FDConflict] at hadj
    obtain ⟨-, ⟨f, hf, hag, b, hb, hne⟩ | ⟨f, hf, hag, b, hb, hne⟩⟩ := hadj
    · exact hne (h f hf t ht u hu hag b hb)
    · exact hne (h f hf u hu t ht hag b hb)
  · intro h f hf t ht u hu hag a ha
    by_contra hne
    have htu : t ≠ u := fun e => hne (congrFun e a)
    refine h ht hu htu ?_
    simp only [fdConflictGraph, SimpleGraph.fromRel_adj, FDConflict]
    exact ⟨htu, Or.inl ⟨f, hf, hag, a, ha, hne⟩⟩

/-- **Repairs are the maximal independent sets of the conflict graph.** Let $A$ be a type of
attributes, $V$ a type of values, $F$ a finite set of functional dependencies over $A$, and $r$
a set of tuples $A \to V$. A subset $S$ of $r$ is a repair of $r$ under $F$ if and only if $S$
is an independent set of the conflict graph of $F$ and every independent subset of $r$ that
contains $S$ is contained in $S$.

Source: [M. Arenas, L. Bertossi, J. Chomicki, X. He, V. Raghavan and J. Spinrad, *Scalar aggregation
in inconsistent databases*, Theoretical Computer Science 296 (2003), 405–434 (§2.3, Proposition 1,
p. 413)][arenas2003scalar], for the conflict graph on the tuples of one relation; this form, with
maximality among the subsets of $r$ in the graph on all tuples, is derived here. -/
theorem isFDRepair_iff (F : Finset (FD A)) (r S : Set (A → V)) :
    IsFDRepair F r S ↔ S ⊆ r ∧ (fdConflictGraph F).IsIndepSet S ∧
      ∀ ⦃S'⦄, S ⊆ S' → S' ⊆ r → (fdConflictGraph F).IsIndepSet S' → S' ⊆ S := by
  simp only [IsFDRepair, satisfies_iff_isIndepSet]

end Cslib.Databases
