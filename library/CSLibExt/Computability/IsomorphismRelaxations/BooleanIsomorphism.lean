/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.WLIdentification
public import Mathlib.Logic.Relation

/-!
# Boolean isomorphism and the system B-ISO

Two finite simple graphs are Boolean isomorphic when a matrix of zeros and ones without zero rows
or columns intertwines their adjacency matrices, and the adjacency matrices of their complements,
in Boolean arithmetic, where a sum is a disjunction and a product is a conjunction. The two graphs
may have different numbers of vertices.

## Main definitions

* `CSLibExt.Computability.IsomorphismRelaxations.BooleanIsomorphic`: Boolean isomorphism of two
  finite simple graphs, the solvability of the system B-ISO.

## Implementation notes

* A graph is main's `CSLibExt.Computability.WLIdentification.Graph`: a number of vertices `order`
  and a simple graph on `Fin order`. The complement graph is Mathlib's `SimpleGraph` complement,
  whose adjacency is $a \ne a'$ together with non-adjacency.
* A matrix of zeros and ones is a relation `X : Fin m → Fin n → Prop` ($X_{ab} = 1$ exactly when
  `X a b`), and a Boolean matrix product is Mathlib's relation composition `Relation.Comp`:
  $(AX)_{ab} = 1$ exactly when $A_{aa'} = 1$ and $X_{a'b} = 1$ for some $a'$.
* `BooleanIsomorphic` is an `abbrev`, so that files importing this one can unfold it.

## References

* [M. Grohe and M. Otto, *Pebble Games and Linear Equations* (§3.1 and §4.2, Definition 4.5 and
  the system B-ISO)][grohe2015pebble] (not read; unverified); read in arXiv:1204.1990v3, whose
  numbering is used (pp. 10 and 16–17).
-/

public section

namespace CSLibExt.Computability.IsomorphismRelaxations

open WLIdentification

/-- **Boolean isomorphism (the system B-ISO).** Let $G$ and $H$ be finite simple undirected graphs
with vertex sets $\{0, \ldots, m-1\}$ and $\{0, \ldots, n-1\}$, and let $A$ and $B$ be their
adjacency matrices: $A_{aa'} = 1$ exactly when the vertices $a$ and $a'$ of $G$ are adjacent, and
$A_{aa'} = 0$ otherwise. Let $A^c$ and $B^c$ be the adjacency matrices of the complement graphs,
with $A^c_{aa'} = 1$ exactly when $a \ne a'$ and $A_{aa'} = 0$. Arithmetic is Boolean, on
$\{0, 1\}$: a sum is the disjunction of its terms and a product is the conjunction of its factors.
Then $G$ and $H$ are Boolean isomorphic when some $m \times n$ matrix $X$ of zeros and ones, in
which every row and every column contains a $1$, satisfies $AX = XB$ and $A^c X = X B^c$. The orders
$m$ and $n$ need not be equal. Here $X$ is a relation (`X a b` says $X_{ab} = 1$), and a Boolean
matrix product is Mathlib's relation composition `Relation.Comp`: $(AX)_{ab} = 1$ exactly when
$A_{aa'} = 1$ and $X_{a'b} = 1$ for some $a'$. The page takes positive orders $m$ and $n$; the
definition makes sense for all orders.

Source: [M. Grohe and M. Otto, *Pebble Games and Linear Equations* (§3.1, and §4.2, Definition 4.5
and the system B-ISO)][grohe2015pebble] (not read; unverified); read in arXiv:1204.1990v3, whose
numbering is used (pp. 10 and 16–17). -/
abbrev BooleanIsomorphic (G H : Graph) : Prop :=
  ∃ X : Fin G.order → Fin H.order → Prop,
    (∀ a, ∃ b, X a b) ∧ (∀ b, ∃ a, X a b) ∧
      Relation.Comp G.graph.Adj X = Relation.Comp X H.graph.Adj ∧
      Relation.Comp G.graphᶜ.Adj X = Relation.Comp X H.graphᶜ.Adj

end CSLibExt.Computability.IsomorphismRelaxations
