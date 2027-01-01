# Identity Frobenius modulo every prime characterizes classical binomial rings

Let $R$ be a commutative ring with identity whose additive group is torsion-free. Then $R$ admits a binomial structure if and only if for every prime number $p$ the Frobenius endomorphism of $R/pR$ is the identity: every residue class $u$ satisfies $u^p=u$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Torsion-free abelian group](../../../../../GroupTheory/abelian-groups/direct-sum-cancellation-for-torsion-free-abelian/is-torsion-free-add-group.md)
- [Binomial structure from rising factorials](binomial-structure.md)
- [Prime number](../../../../../NumberTheory/primes-primality/prime-number.md)
- [Ideal of a ring](../../../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Quotient ring of a commutative ring by an ideal](../../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [The Frobenius power endomorphism](../../../../../Algebra/rings-and-fields/frobenius-endomorphism-basics/power-endomorphism.md), for nonzero quotients. On a zero quotient the statement still uses the equation $u^p=u$.

## Proof depends on

- [A shift changes falling factorials into rising factorials](factorial-shift.md)
- [The prime power endomorphism acts by taking powers](../../../../../AlgebraicGeometry/schemes-and-morphisms/frobenius-and-perfection/frobenius-geometry/prime-power-endomorphism-apply.md)
- [The Fermat polynomial takes integer values](fermat-polynomial.md)
- [Binomial polynomials form an integral basis in one variable](binomial-polynomial-basis.md)
- [Prime congruences imply factorial divisibility](factorial-divisibility-from-prime-congruences.md)
- [The binomial coefficient operation on a binomial structure](binomial-coefficient-operation.md)
- [The falling factorial as a polynomial over a ring](../../../../../Algebra/orthogonal-polynomials/rising-and-falling-factorial-polynomials/falling-factorial-polynomial.md)
- [The rising factorial as a polynomial over a semiring](../../../../../Algebra/orthogonal-polynomials/rising-and-falling-factorial-polynomials/rising-factorial-polynomial.md)
- [A falling factorial is a shifted rising factorial](falling-as-shifted-rising.md)
- [The falling factorial as a multiple of the binomial coefficient](falling-factorial-and-binomial-coefficient.md)

## Expansion

- Relate the power equation on the quotient to the condition $a^p-a\in pR$ for each $a\in R$. Include the case $pR=R$.
- Separate the two directions between these prime congruences and divisibility of every falling factorial of length $n$ by $n!$. For the converse, isolate the required exponent of each prime in $n!$, not just one factor of that prime. This is the step from (d) to (c) in Xantcha's list below.
- Use the shift between falling and rising factorials to assemble the binomial operation from the divisibilities. Account for uniqueness using additive torsion freedom.

## Sources

- G. Horel, [*Binomial rings and homotopy theory*](https://geoffroy.horel.org/binomial.pdf), *J. Reine Angew. Math.* **813** (2024), 283–305, DOI `10.1515/crelle-2024-0039`, §1, Definition 1.1, Notation 1.2 and Remark 1.3, p. 3 of the author's copy, for the falling-factorial condition and the criterion by Frobenius lifts of the identity.
- Q. R. Xantcha, [*Binomial Rings: Axiomatisation, Transfer and Classification*](https://arxiv.org/pdf/1104.1931v4), arXiv:1104.1931v4, p. 2, item 2(c)–(e) and the sentence following the list, for the three formulations in the expansion. This preprint attributes the equivalences to Elliott.
- J. Elliott, [*Binomial rings, integer-valued polynomials, and $\lambda$-rings*](https://doi.org/10.1016/j.jpaa.2005.09.003), *J. Pure Appl. Algebra* **207** (2006), 165–185, Theorems 4.1–4.2 (not read; unverified).
