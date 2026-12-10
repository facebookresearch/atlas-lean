# The colon of an ideal by an element

Given an ideal $I$ of a commutative ring $A$ with identity and $x\in A$, the **colon ideal**
$(I:x)$ is the set of scalars whose product with $x$ belongs to $I$:

$$
(I:x)=\{r\in A\mid rx\in I\}.
$$

## Remarks

The more general [Submodule.colon](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Colon.lean#L34 "Submodule.colon") takes a submodule $N$ of a left module $M$ over a
semiring $R$ with identity and a subset $T$ of $M$. It is the left ideal of $r\in R$
with $rt\in N$ for all $t\in T$; $R$ need not be commutative and the additive structure of $M$
need only be a commutative monoid. Taking $M=A$, $N=I$ and $T=\{x\}$ gives the element colon.

## Sources

- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (March 23, 2020), §19, notation just before Lemma 19.9, p. 90.
