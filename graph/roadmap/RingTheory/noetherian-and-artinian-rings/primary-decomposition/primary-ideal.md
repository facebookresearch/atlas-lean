# Primary ideals and their specified radicals

Let $Q$ be an ideal of a commutative ring $A$ with identity. Call $Q$ **primary** if it is
proper and, for each $b\in A$, it satisfies the following test: if there is an $a\notin Q$
with $ab\in Q$, then $b^n\in Q$ for some positive integer $n$.

For a prime ideal $P$ of $A$, saying that $Q$ is **$P$-primary** means both that $Q$ is primary
and that its radical $\sqrt Q$ equals $P$.

## Remarks

Mathlib's [Ideal.IsPrimary](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/IsPrimary.lean#L31 "Ideal.IsPrimary") applies to ideals of any commutative semiring with identity.
It regards the ideal as a submodule of the scalars. The equivalent product test
([Ideal.isPrimary_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/IsPrimary.lean#L35 "Ideal.isPrimary_iff")) requires properness and says that a product in the ideal
has its first factor in the ideal or its second in the radical. The notation $P$-primary
specifies which radical the primary ideal has.

## Sources

- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03, Definition 19.1 and the terminology after Proposition 19.2, p. 89 (ideals in a commutative ring).
