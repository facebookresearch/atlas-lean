# Testing additive maps on one-coordinate functions

Let $I$ be an index type and let $M,N$ be types with addition and a two-sided zero, and let $f,g$ be zero- and addition-preserving maps from the finitely supported $M$-valued functions on $I$ to $N$. If they agree on every function supported at a single prescribed index with any prescribed value there, then $f=g$.

## Idea

The input functions decompose into contributions from individual coordinates. Comparing these contributions suffices to compare the additive maps.

## Statements

- [Testing additive maps on one-coordinate functions (`Finsupp.addHom_ext`)](the-statement-in-detail.md).

## In Mathlib

- [Testing homomorphisms in the dependent case when equality of indices is decidable](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/DFinsupp/Ext.lean#L48 "DFinsupp.addHom_ext").
