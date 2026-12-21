# Partial suprema of an indexed family

Let $I$ be a preorder with a finite enumeration of each lower ray and $L$ a join semilattice. The partial suprema of $f:I\to L$ form the monotone map sending $i\in I$ to the finite join of all $f(j)$ with $j\le i$. This join has at least one term because $i\le i$.

## Sources

- Mathlib, [`partialSups`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/PartialSups.lean#L55 "partialSups").
