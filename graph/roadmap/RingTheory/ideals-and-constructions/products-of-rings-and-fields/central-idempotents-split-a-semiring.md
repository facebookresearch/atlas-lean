# A complete family of central idempotents splits a semiring

Let $R$ be an associative unital semiring and $I$ a finite set. Suppose $(e_i)_{i\in I}$ is a family in $R$ such that each $e_i$ is idempotent and commutes with every element of $R$, $e_ie_j=0$ whenever $i\ne j$, and $\sum_{i\in I}e_i=1$. For each $i$ let $e_i R e_i=\{e_i r e_i:r\in R\}$ carry the operations inherited from $R$, with multiplicative identity $e_i$. There is a semiring isomorphism

$$
R\longrightarrow\prod_{i\in I} e_i R e_i,\qquad r\longmapsto(e_i r e_i)_{i\in I}.
$$

Its inverse takes a tuple to the sum of its entries in $R$. Zero idempotents are allowed. For an empty index set, the completeness assumption reads $0=1$.

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, 1 September 2013, <https://web.mit.edu/18.705/www/13Ed.pdf>, (1.11) and Proposition (1.13), p. 5, for the two summands $Re$ and $R(1-e)$ of a commutative ring, with multiplication by each idempotent as projection; the finite central family in a semiring is not in the cited proposition.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [CompleteOrthogonalIdempotents.ringEquivOfIsMulCentral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Idempotents.lean#L594 "CompleteOrthogonalIdempotents.ringEquivOfIsMulCentral").
