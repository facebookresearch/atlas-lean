/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.ModelTheory.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Monotone classes of coloured digraphs

A coloured digraph is a structure in a relational first-order signature whose relation symbols
have arity at most two (`Signature`). This module defines when a class of such structures is
monotone (`IsMonotone`), the underlying graph of a structure (`underlyingGraph`) and the class of
the underlying graphs of the members of a class (`underlyingClass`).

## Conventions

A class of structures is a predicate on a carrier type in one fixed universe together with a
structure on it, and a class of graphs is a predicate on a vertex type together with a simple
graph on it. Homomorphisms are `FirstOrder.Language.Hom`, which preserve relations without having
to reflect them.
-/

public section

namespace FirstOrder.ColoredDigraph

open Language Structure

universe u v w

/-- **Signature of coloured digraphs.** A relational signature with symbols of arity at most two:
a first-order language $L$ without function symbols, constant symbols included, each of whose
relation symbols has arity $0$, $1$ or $2$. A structure in such a signature is a coloured digraph.

The encoding of such a signature as a language together with these two conditions is introduced
here.

Source: as defined on the repository page [Monotone classes of coloured digraphs](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/GraphTheory/graph-families-and-operations/logical-structure-of-graph-classes/monotone-nowhere-dense-tameness/monotone-classes.md),
which credits [H. Adler and I. Adler, *Interpreting nowhere dense graph classes as a classical
notion of model theory* (Accepted manuscript, §4, definition of the underlying (Gaifman) graph,
and §5, definition immediately before Theorem 9)][adler2014interpreting] (not read; unverified). -/
structure Signature where
  /-- The first-order language. -/
  language : Language.{u, v}
  /-- The language has no function symbols, constant symbols included. -/
  isRelational : language.IsRelational
  /-- Every relation symbol has arity at most two. -/
  isEmpty_relations : ∀ n, 2 < n → IsEmpty (language.Relations n)

variable (σ : Signature.{u, v})

/-- **Monotone class of coloured digraphs.** Fix a relational signature $L$ whose relation symbols
have arity at most two, so that the $L$-structures are the coloured digraphs. A homomorphism
$h \colon M \to N$ of $L$-structures maps every tuple in the interpretation in $M$ of a relation
symbol to a tuple in its interpretation in $N$: it preserves each relation but need not reflect
it. A class $\mathcal C$ of $L$-structures, all with carriers in one universe, is monotone if,
whenever a structure $M$ admits an injective homomorphism into some $N \in \mathcal C$, one has
$M \in \mathcal C$. The empty class is monotone.

The encoding of a class as a property of a carrier together with an $L$-structure on it is
introduced here.

Source: as defined on the repository page [Monotone classes of coloured digraphs](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/GraphTheory/graph-families-and-operations/logical-structure-of-graph-classes/monotone-nowhere-dense-tameness/monotone-classes.md),
which credits [H. Adler and I. Adler, *Interpreting nowhere dense graph classes as a classical
notion of model theory* (Accepted manuscript, §4, definition of the underlying (Gaifman) graph,
and §5, definition immediately before Theorem 9)][adler2014interpreting] (not read; unverified). -/
def IsMonotone (C : ∀ M : Type w, σ.language.Structure M → Prop) : Prop :=
  ∀ (M N : Type w) [iM : σ.language.Structure M] [iN : σ.language.Structure N]
    (f : σ.language.Hom M N), Function.Injective f → C N iN → C M iM

/-- **Underlying graph of a coloured digraph.** For a structure $M$ in a relational signature $L$
whose relation symbols have arity at most two, the underlying graph has the elements of $M$ as
vertices and an undirected edge between distinct elements $a$ and $b$ when both occur in one tuple
$(x_1, \dots, x_n)$ in the interpretation in $M$ of a relation symbol of arity $n$. Directions and
labels are forgotten, and a loop $(a, a)$, a unary tuple and a nullary symbol create no edge.

Source: as defined on the repository page [Monotone classes of coloured digraphs](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/GraphTheory/graph-families-and-operations/logical-structure-of-graph-classes/monotone-nowhere-dense-tameness/monotone-classes.md),
which credits [H. Adler and I. Adler, *Interpreting nowhere dense graph classes as a classical
notion of model theory* (Accepted manuscript, §4, definition of the underlying (Gaifman) graph,
and §5, definition immediately before Theorem 9)][adler2014interpreting] (not read; unverified). -/
def underlyingGraph (M : Type w) [σ.language.Structure M] : SimpleGraph M where
  Adj a b := a ≠ b ∧ ∃ (n : ℕ) (R : σ.language.Relations n) (x : Fin n → M),
    RelMap R x ∧ a ∈ Set.range x ∧ b ∈ Set.range x
  symm := ⟨fun _ _ ⟨hab, n, R, x, hR, ha, hb⟩ => ⟨hab.symm, n, R, x, hR, hb, ha⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **Class of underlying graphs.** For a class $\mathcal C$ of structures in a relational
signature $L$ whose relation symbols have arity at most two, $\overline{\mathcal C}$ is the class
of the underlying graphs of the members of $\mathcal C$. The underlying graph of an $L$-structure
$M$ has the elements of $M$ as vertices and an edge between distinct $a$ and $b$ when both occur
in one tuple in the interpretation of a relation symbol. A simple graph $G$ on a vertex set $V$
belongs to $\overline{\mathcal C}$ when some $L$-structure on $V$ belongs to $\mathcal C$ and has
underlying graph $G$.

The encoding of a class of graphs as a property of a vertex type together with a simple graph on
it is introduced here.

Source: as defined on the repository page [Monotone classes of coloured digraphs](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/GraphTheory/graph-families-and-operations/logical-structure-of-graph-classes/monotone-nowhere-dense-tameness/monotone-classes.md),
which credits [H. Adler and I. Adler, *Interpreting nowhere dense graph classes as a classical
notion of model theory* (Accepted manuscript, §4, definition of the underlying (Gaifman) graph,
and §5, definition immediately before Theorem 9)][adler2014interpreting] (not read; unverified). -/
def underlyingClass (C : ∀ M : Type w, σ.language.Structure M → Prop) (V : Type w)
    (G : SimpleGraph V) : Prop :=
  ∃ inst : σ.language.Structure V, C V inst ∧ @underlyingGraph σ V inst = G

-- `IsMonotone` unfolded, for use where the definition is not exposed.
theorem isMonotone_iff (C : ∀ M : Type w, σ.language.Structure M → Prop) :
    IsMonotone σ C ↔ ∀ (M N : Type w) [iM : σ.language.Structure M]
      [iN : σ.language.Structure N] (f : σ.language.Hom M N),
        Function.Injective f → C N iN → C M iM := by
  rw [IsMonotone]

-- Adjacency in `underlyingGraph` unfolded, for use where the definition is not exposed.
theorem underlyingGraph_adj (M : Type w) [σ.language.Structure M] (a b : M) :
    (underlyingGraph σ M).Adj a b ↔ a ≠ b ∧ ∃ (n : ℕ) (R : σ.language.Relations n)
      (x : Fin n → M), RelMap R x ∧ a ∈ Set.range x ∧ b ∈ Set.range x := by
  rw [underlyingGraph]

-- `underlyingClass` unfolded, for use where the definition is not exposed.
theorem underlyingClass_iff (C : ∀ M : Type w, σ.language.Structure M → Prop) (V : Type w)
    (G : SimpleGraph V) :
    underlyingClass σ C V G ↔
      ∃ inst : σ.language.Structure V, C V inst ∧ @underlyingGraph σ V inst = G := by
  rw [underlyingClass]

end FirstOrder.ColoredDigraph
