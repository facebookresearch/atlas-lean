# Any two sets are comparable in cardinality (using the axiom of choice)

Assuming choice, for any types $A$ and $B$, possibly in different universes, either there exists an injection $A\to B$ or there exists an injection $B\to A$. This compares types by embeddings without requiring their cardinal numbers to belong to the same universe. Unlike [Schröder–Bernstein](schroeder-bernstein.md), it assumes no embedding in either direction.

## Sources

- Herbert B. Enderton, Elements of Set Theory, Academic Press, 1977.
- [`Function.Embedding.total`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/Cardinal/SchroederBernstein.lean#L146 "Function.Embedding.total").
