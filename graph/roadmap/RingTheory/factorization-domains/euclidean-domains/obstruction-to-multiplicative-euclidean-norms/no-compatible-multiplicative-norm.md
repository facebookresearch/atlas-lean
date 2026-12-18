# Euclidean division without a multiplicative norm

Let $R$ be a commutative integral domain with identity. For a well-ordered set $(S,\le)$, a **Euclidean norm** is a map $\varphi:R\setminus\{0\}\to S$ with the following division property: whenever $a,b\in R$, $b\ne 0$ and $b\nmid a$, there exists $q\in R$ such that

$$
\varphi(a-qb)<\varphi(b).
$$

Here $a-qb$ is nonzero because $b\nmid a$. Exact division does not require a value for $\varphi(0)$. Definition 1.1 uses $S=\mathbb N$, including zero, with its usual order.

For a monoid $(M,\cdot,1)$ with a well-order $\le$, the compatibility in (1.3) means that $u\le v$ implies $uw\le vw$ for every $u,v,w\in M$. This is a **nonstrict** inequality in the target, unlike the strict decrease required of a remainder. A norm with values in $M$ is **multiplicative** if $\varphi(ab)=\varphi(a)\varphi(b)$ for all nonzero $a,b\in R$.

**Theorem (Dastrup–Nielsen).** Some integral domain $R$ has a Euclidean norm with values in $\mathbb N$, yet for every compatibly well-ordered monoid $M$, no multiplicative map $R\setminus\{0\}\to M$ is a Euclidean norm on $R$.

## Depends on

- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../../Algebra/rings-and-fields/domain.md) gives the domain condition, used here for commutative rings with identity.
- [A natural-number Euclidean function on an integral domain](../euclidean-division.md) describes the division step; Dastrup and Nielsen’s Definition 1.1 requires this step, not the additional monotonicity of the norm under multiplication used in that page’s classical convention.
- [Multiplication-preserving maps and group homomorphisms](../../../../GroupTheory/semigroups-and-monoids/group-homomorphism.md) gives the product identity on $R\setminus\{0\}$. The target combines a [Strict total order](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/strict-total-orders/strict-total-order.md) with the well-foundedness in [Well-founded induction](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/well-founded-induction.md), so each nonempty subset has a least element; (1.3) additionally requires right multiplication to preserve $\le$ (`MulRightMono`).

## Proof depends on


- Proposition 2.6 allows selected nonassociate primes of a unique factorization domain to be split into pairs of new primes, preserving unique factorization and the primes outside the selected associate classes.
- Lemmas 3.1–3.2 show that a nonzero nonunit of least norm is prime and that, for a multiplicative norm with compatible order, division by the square of a least-norm prime can always leave a remainder that is zero, a unit or a prime.
- Proposition 3.5 and Corollary 3.6 produce, for each candidate least-norm prime in the constructed domain, a numerator for which every remainder modulo that prime’s square has at least two prime factors counted with multiplicity.
- Theorem 3.7 proves Euclidean division on the same domain using a natural-number norm obtained by summing the squares of the exponents in a prime factorization.
- [Freely adjoining two factors preserves the domain property](free-factorization-domain.md)
- [A least-norm nonzero nonunit is prime](least-norm-nonunit-is-prime.md)
- [Division by a least-norm prime squared leaves zero, a unit, or a prime](least-norm-prime-square-remainder.md)
- [Squared prime-exponent weight](squared-prime-exponent-weight.md)

## Expansion

Complete the construction of the common ring in §3: show that simultaneous splitting preserves unique factorization and the unselected primes (Proposition 2.6), then establish stabilization in the directed union and identify the primes that survive localization. For ordinary division, prove that the squared prime-exponent weight strictly decreases on this ring whenever division is not exact: after removing a common factor, use a remainder that becomes a unit for a denominator with no repeated prime factor, and a remainder that splits into two new primes coprime to the removed factor in the repeated-factor case (Theorem 3.7). For universal exclusion, prove the stable-prime factor count in Proposition 3.5 and transfer it through localization, including the choice of a stable representative of each candidate least-norm prime. Show that its chosen numerator leaves at least two prime factors, counted with multiplicity, for every quotient modulo the prime's square, and apply the prime-square remainder constraint (Corollary 3.6). Keep nonstrict preservation of the monoid order under right multiplication separate from the strict decrease required of a nonzero Euclidean remainder.

## Related results

- [The Euclidean order types are exactly the ordinal powers of omega](https://github.com/facebookresearch/atlas-lean/blob/b5a91411d74e9af8269a28b58477a0ec963e1dd6/graph/roadmap/RingTheory/factorization-domains/euclidean-domains/minimal-euclidean-norms-and-their-order-types/which-ordinals-occur-as-euclidean-order-types.md) classifies the order types of least Euclidean norms; it does not decide whether a multiplication-preserving Euclidean norm exists.

## Sources

- Caleb J. Dastrup and Pace P. Nielsen, *Euclidean domains with no multiplicative norms*, *Communications in Algebra* **53** (2025), no. 10. DOI: `10.1080/00927872.2025.2478223`; Zbl 1586.13023. Locators for [arXiv:2501.05573v2](https://arxiv.org/pdf/2501.05573v2): Definition 1.1 and multiplicativity on p. 1; compatibility (1.3) and Theorem 1.4 on p. 2; Proposition 2.6 on p. 5; §3, Lemmas 3.1–3.2 on p. 6, Proposition 3.5 on pp. 9–11, Corollary 3.6 on p. 11 and Theorem 3.7 on pp. 11–12.
