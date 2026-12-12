# The kernel of truncation is detected by the first Witt coordinates

Fix a prime $p$ and a commutative ring $R$ with identity. For $x=(x_i)_{i\geq0}\in W(R)$ and $n\geq0$, let $\pi_n$ be the map to the length-$n$ Witt ring. Then

$$x\in\ker(\pi_n)\quad\Longleftrightarrow\quad x_i=0\ \text{for every }0\leq i<n.$$

These are the Witt coordinates of $x$, not its ghost components. The criterion imposes no torsion condition on $R$.

## Related results

- [Every finite Witt vector lifts to an infinite Witt vector](projection-onto-finite-length.md)
- [Ghost components determine Witt vector coefficients](../coeff-eq-coeff-of-forall-ghost-component.md)

## Sources

- Joseph Rabinoff, [*The Theory of Witt Vectors*](https://arxiv.org/pdf/1409.7445v1), arXiv:1409.7445v1 (2014), Definition 2.4, p. 5, distinguishes Witt coordinates from ghost components; Notation 4.1, p. 12, introduces the finite projections. The displayed kernel test is the pinned theorem.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [WittVector.mem_ker_truncate](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Truncated.lean#L307 "WittVector.mem_ker_truncate").
