# The radical as an intersection of homogeneous primes

Let $A$ be a commutative ring with identity, internally graded over a linearly ordered commutative additive monoid such that $d+c\le e+c$ if and only if $d\le e$. If $I$ is a homogeneous ideal, then its ordinary radical is

$$\sqrt I=\bigcap_{\substack{P\supseteq I\\ P\text{ homogeneous and prime}}}P.$$

Equivalently, some positive power of $x\in A$ lies in $I$ exactly when $x$ belongs to every homogeneous prime ideal containing $I$. All homogeneous primes containing $I$ are included; there is no extra condition involving the irrelevant ideal. If $I=A$, the family is empty and its intersection is $A$.

## Related results

- [The homogeneous core of a prime ideal is prime](prime-core.md)
- [The radical of a homogeneous ideal is homogeneous](https://github.com/facebookresearch/atlas-lean/blob/756084124bba2c6a555d837046908f321601849d/graph/roadmap/RingTheory/commutative-rings/homogeneous-ideals-and-their-radicals/radical-preserves-homogeneity.md)
- [The radical of an ideal is the intersection of the prime ideals containing it](../../ideals-and-ideal-operations/products-and-powers-of-ideals/radical-intersection-primes.md)

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Theorem (3.29), p. 14: the ordinary radical as the intersection of **all** prime ideals containing an ideal of a commutative ring. This is the ungraded comparison, not the restriction to homogeneous primes.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Ideal.IsHomogeneous.radical_eq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/Radical.lean#L155 "Ideal.IsHomogeneous.radical_eq").
