# Identity Frobenius modulo every prime characterizes classical binomial rings

Let $R$ be a commutative ring with identity and torsion-free additive group. Then $R$ admits a binomial structure for its usual powers if and only if, for every prime $p$, the Frobenius endomorphism

$$
\operatorname{Fr}_p:R/pR\longrightarrow R/pR,\qquad u\longmapsto u^p
$$

is the identity. Here $pR$ is the ideal of multiples of $p\cdot 1_R$. The condition includes the case $pR=R$, when the quotient has just one element.

In classical falling-factorial notation, the binomial condition is

$$
\prod_{i=0}^{n-1}(a-i\cdot 1_R)\in n!R
\qquad(a\in R,\ n\in\mathbb Z_{\ge 0}).
$$

Here $n!R$ denotes the ideal of multiples of $n!\cdot 1_R$, and the empty product is $1_R$.

## Depends on

- [Commutative ring with identity](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Torsion-free abelian group](../../../../../GroupTheory/abelian-groups/direct-sum-cancellation-for-torsion-free-abelian/is-torsion-free-add-group.md)
- [Binomial structure from rising factorials](binomial-structure.md)
- [The binomial coefficient operation on a binomial structure](binomial-coefficient-operation.md)
- [The recursive factorial function](../../../../../Combinatorics/elementary-enumeration/factorials-and-factorial-powers/the-recursive-factorial-function.md)
- [Prime number](../../../../../NumberTheory/primes-primality/prime-number.md)
- [Ideal of a ring](../../../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Quotient ring of a commutative ring by an ideal](../../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [The prime power endomorphism on a ring in which the prime vanishes](../../../../../AlgebraicGeometry/schemes-and-morphisms/frobenius-and-perfection/frobenius-geometry/prime-power-endomorphism.md)

## Proof depends on

- [A shift changes falling factorials into rising factorials](factorial-shift.md)
- [The prime power endomorphism acts by taking powers](../../../../../AlgebraicGeometry/schemes-and-morphisms/frobenius-and-perfection/frobenius-geometry/prime-power-endomorphism-apply.md)
- [Quotient ring of a commutative ring by an ideal](../../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [The Fermat polynomial takes integer values](fermat-polynomial.md)
- [Binomial polynomials form an integral basis in one variable](binomial-polynomial-basis.md)
- [Prime congruences imply factorial divisibility](factorial-divisibility-from-prime-congruences.md)

## Sources

- Geoffroy Horel, [*Binomial rings and homotopy theory*](https://geoffroy.horel.org/binomial.pdf), *J. Reine Angew. Math.* **813** (2024), 283–305, §1, Definition 1.1, Notation 1.2 and Remark 1.3, p. 3 of the author’s copy. Horel attributes the characterization by Frobenius lifts to Elliott.
- Mathlib, [BinomialRing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Binomial.lean#L75 "BinomialRing") and [Ring.choose](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Binomial.lean#L385 "Ring.choose"), for the rising-factorial convention and the shift of argument.
