# Normal domain

Let $R$ be an integral domain, a nonzero commutative ring with identity in which $ab = 0$ implies $a = 0$ or $b = 0$, and let $K$ be its field of fractions. An element of $K$ is *integral* over $R$ if it is a root of a monic polynomial with coefficients in $R$. The *normalization* of $R$ is its integral closure in $K$, the set of elements of $K$ that are integral over $R$. The domain $R$ is *normal*, or *integrally closed* in $K$, if its normalization is $R$ itself: every element of $K$ that is integral over $R$ lies in $R$.

## Remarks

Mathlib's [IsIntegrallyClosed](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IntegralClosure/IntegrallyClosed.lean#L74 "IsIntegrallyClosed") uses the total ring of fractions of a commutative ring. For the domain in this definition, that ring is the field of fractions.

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, Worldwide Center of Mathematics, 2013 edition, author-hosted copy https://web.mit.edu/18.705/www/13Ed.pdf: Definition (10.21), p. 63, for integral dependence, and Definition (10.30), p. 64, for normalization and normal domains.
- The Stacks Project Authors, *The Stacks Project*, Definition 10.37.1, Tag 0309, https://stacks.math.columbia.edu/tag/0309 (revision 58aa526), for a normal domain as one integrally closed in its field of fractions, with Definition 10.36.9, Tag 00GP, https://stacks.math.columbia.edu/tag/00GP, for being integrally closed.
