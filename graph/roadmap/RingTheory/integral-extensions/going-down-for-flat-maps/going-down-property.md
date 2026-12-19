# The going-down property for a ring map

Let $f:R\to S$ be a unital map of commutative rings. It satisfies **going down** if the following condition holds. Given a prime ideal $Q$ of $S$ and a prime ideal $p$ of $R$ strictly contained in $f^{-1}(Q)$, one can find a prime $P$ of $S$ contained in $Q$ with $f^{-1}(P)=p$. The contraction $f^{-1}(Q)$ is the prime of $R$ lying under the specified $Q$.

## Sources

- The Stacks Project, *Commutative Algebra*, [Tag 00HV](https://stacks.math.columbia.edu/tag/00HV), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, the going-down clause of the definition. The source permits equality between the two base primes; the pinned predicate tests strict containment.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.HasGoingDown](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/GoingDown.lean#L43 "Algebra.HasGoingDown").
