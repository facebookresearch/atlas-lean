# Prime ideal of a commutative ring

Let $R$ be a commutative ring with identity $1$, where the zero ring, in which $1 = 0$, is allowed. An ideal $\mathfrak p$ of $R$ is *prime* if $1 \notin \mathfrak p$ and, for all $x, y \in R$, $xy \in \mathfrak p$ implies $x \in \mathfrak p$ or $y \in \mathfrak p$. Equivalently, the complement $R \setminus \mathfrak p$ is a multiplicative subset of $R$: it contains $1$, and it contains $xy$ whenever it contains $x$ and $y$.

## Depends on

- [Ideal of a ring](../ideal.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)

## Remarks

- Mathlib defines prime ideals for every semiring, as the ideals $I \ne R$ such that $xy \in I$ implies $x \in I$ or $y \in I$ (left ideals when the semiring is not commutative): [Ideal.IsPrime](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Prime.lean#L40 "Ideal.IsPrime").

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, Worldwide Center of Mathematics, version of September 1, 2013, https://web.mit.edu/18.705/www/13Ed.pdf, Definition (2.1), p. 7, with the conventions on rings of (1.1), p. 1.
- J. S. Milne, *A Primer of Commutative Algebra*, version 4.03, 2020, https://www.jmilne.org/math/xnotes/CA.pdf, Section 2, p. 4, where a prime ideal is a proper ideal $\mathfrak p$ with $ab \in \mathfrak p$ implying $a \in \mathfrak p$ or $b \in \mathfrak p$.
