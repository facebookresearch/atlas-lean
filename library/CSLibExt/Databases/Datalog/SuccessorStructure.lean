/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Fin.Basic

/-!
# Successor structures

A successor structure is a relational structure `(B, S, N)`, with a binary relation `S` and a
unary relation `N` on `B`, whose elements can be enumerated without repetition as
`b₀, b₁, …`, finitely or indexed by `ℕ`, so that `S` holds exactly between consecutive
elements and `N` exactly at `b₀`. `IsSuccessorStructure S N` states this, and
`isSuccessorStructure_iff` unfolds it.

## References

* [M. Grohe and G. Schwandtner, *The complexity of Datalog on linear orders* (Section 4, p. 6)
  ][grohe2009datalog].
-/

public section

namespace Cslib.Databases.Datalog

universe u

/-- **Successor structures.** A relational structure $(B, S, N)$, with a binary relation
$S \subseteq B \times B$ and a unary relation $N \subseteq B$, is a *successor structure* when $B$
has a bijective enumeration $(b_i)_{i \in I}$ such that $S$ holds of $(x, y)$ exactly when
$x = b_i$ and $y = b_{i+1}$ for some $i$ with $i, i + 1 \in I$, and $N$ holds of $x$ exactly when
$x = b_0$. Here either $I = \{0, \ldots, n\}$ for a natural number $n$, written as `Fin (n + 1)`,
so that $B$ has $n + 1 \ge 1$ elements, or $I = \mathbb N$.

Source: [M. Grohe and G. Schwandtner, *The complexity of Datalog on linear orders* (Section 4,
definition of a successor structure, p. 6)][grohe2009datalog]; the index sets are those of the
ATLAS roadmap page *Successor structures*, which makes the source's enumeration $b_0, b_1, \ldots$
explicit. -/
def IsSuccessorStructure {B : Type u} (S : B → B → Prop) (N : B → Prop) : Prop :=
  (∃ (n : ℕ) (b : Fin (n + 1) ≃ B),
      (∀ x y, S x y ↔ ∃ i : Fin n, x = b i.castSucc ∧ y = b i.succ) ∧ ∀ x, N x ↔ x = b 0) ∨
    ∃ b : ℕ ≃ B, (∀ x y, S x y ↔ ∃ i, x = b i ∧ y = b (i + 1)) ∧ ∀ x, N x ↔ x = b 0

/-- `IsSuccessorStructure S N` holds exactly when there is a finite enumeration
`b : Fin (n + 1) ≃ B` or an infinite one `b : ℕ ≃ B` under which `S` relates exactly the
consecutive pairs `(b i, b (i + 1))` and `N` holds exactly at `b 0`. -/
theorem isSuccessorStructure_iff {B : Type u} (S : B → B → Prop) (N : B → Prop) :
    IsSuccessorStructure S N ↔
      (∃ (n : ℕ) (b : Fin (n + 1) ≃ B),
        (∀ x y, S x y ↔ ∃ i : Fin n, x = b i.castSucc ∧ y = b i.succ) ∧ ∀ x, N x ↔ x = b 0) ∨
      ∃ b : ℕ ≃ B, (∀ x y, S x y ↔ ∃ i, x = b i ∧ y = b (i + 1)) ∧ ∀ x, N x ↔ x = b 0 := by
  unfold IsSuccessorStructure
  exact Iff.rfl

end Cslib.Databases.Datalog
