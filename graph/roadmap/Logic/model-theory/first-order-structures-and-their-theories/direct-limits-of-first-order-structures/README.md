# Direct limits of first-order structures

Take first-order structures for one language indexed by a directed preorder, with embeddings along its inequalities that respect identities and composition. Their direct-limit carrier is the quotient of pairs $(i,x)$, where $x$ belongs to the structure at $i$. Two pairs are identified precisely when their images agree at some common upper index.

## Idea

An element can be represented at different stages without becoming a different element of the limit: what matters is what happens after the stages meet.

## Statements

- [Eventual equality in a directed system](eventual-equality-in-a-directed-system.md) (`FirstOrder.Language.DirectLimit`).

## In Mathlib

- [The equivalence relation given by agreement at a common stage](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/DirectLimit.lean#L126 "FirstOrder.Language.DirectLimit.setoid").
