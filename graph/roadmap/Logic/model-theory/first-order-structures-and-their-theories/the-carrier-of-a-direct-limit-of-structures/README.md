# The carrier of a direct limit of structures

Take first-order structures for one language indexed by a directed preorder, with embeddings along its inequalities that respect identities and composition. Their direct-limit carrier is the quotient of pairs $(i,x)$, where $x$ belongs to the structure at $i$. Two pairs are identified precisely when their images agree at some common upper index.

## Idea

Think of a chain of inclusions. An element appearing at the first stage also appears at every later stage, but contributes only one element to the limit. The common-stage test gives the same bookkeeping when the embeddings are not literal inclusions.

## Statements

- [Eventual equality in a directed system](eventual-equality-in-a-directed-system.md) (`FirstOrder.Language.DirectLimit`).

## In Mathlib

- [The equivalence relation given by agreement at a common stage](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/DirectLimit.lean#L126 "FirstOrder.Language.DirectLimit.setoid").
