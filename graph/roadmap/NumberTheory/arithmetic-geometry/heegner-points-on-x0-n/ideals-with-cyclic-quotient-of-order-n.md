# Ideals with quotient $\mathbb{Z}/N\mathbb{Z}$ when the prime factors of $N$ split

Let $K$ be a quadratic field with ring of integers $\mathcal{O}_K$ and nontrivial automorphism $x \mapsto \bar{x}$, and
let $N \ge 1$ be an integer all of whose prime factors split in $K$. For a prime $p \mid N$ write
$p\mathcal{O}_K = P_p \bar{P}_p$ with $P_p \ne \bar{P}_p$ prime, and let $p^{e_p}$ be the exact power of $p$ dividing $N$.
In this page $d$ denotes a positive divisor of $N$ with $\gcd(d, N/d) = 1$. Then:

1. The ideals $\mathcal{N}$ of $\mathcal{O}_K$ with $\mathcal{O}_K/\mathcal{N} \cong \mathbb{Z}/N\mathbb{Z}$ are exactly the
   products $\prod_{p \mid N} Q_p^{e_p}$ with $Q_p \in \{P_p, \bar{P}_p\}$ for every $p$, and each of them satisfies
   $\mathcal{N}\bar{\mathcal{N}} = N\mathcal{O}_K$.
2. For such an ideal $\mathcal{N}$ put $\mathcal{N}_d = \mathcal{N} + d\mathcal{O}_K$. Then
   $\mathcal{N} = \mathcal{N}_d\,\mathcal{N}_{N/d}$, $\mathcal{N}_d\,\bar{\mathcal{N}}_d = d\mathcal{O}_K$, and the ideals
   $\mathcal{N}_d$ and $\bar{\mathcal{N}}_d$ are both coprime to $\mathcal{N}_{N/d}$.
3. If $\mathcal{N}$ and $\mathcal{N}'$ are two such ideals, there is exactly one $d$ with
   $\mathcal{N}' = \bar{\mathcal{N}}_d\,\mathcal{N}_{N/d}$: the product of the $p^{e_p}$ over the primes $p \mid N$ at which
   $\mathcal{N}$ and $\mathcal{N}'$ have different prime factors.

## Depends on

- [Decomposition of rational primes in a quadratic field](../../algebraic-number-theory/quadratic-fields/ideals-and-orders-in-quadratic-fields/quadratic-field-prime-decomposition.md), for the primes that split and their two prime factors

## Proof depends on

- [Decomposition of rational primes in a quadratic field](../../algebraic-number-theory/quadratic-fields/ideals-and-orders-in-quadratic-fields/quadratic-field-prime-decomposition.md): a split $p$ gives $p\mathcal O_K=P_p\bar P_p$ with $P_p\ne\bar P_p$ of norm $p$, conjugate to each other; an inert or ramified $q$ has primes of norm $q^2$ or $q$ with $q$ not split.
- [Unique factorisation of ideals in a Dedekind domain](../../../RingTheory/dedekind-domains/ideal-unique-factorization.md): unique factorisation of the nonzero ideals of $\mathcal O_K$, so that ideals are compared by the exponents of their prime factors, and divisibility is reverse containment, $I\mid J$ exactly when $J\subseteq I$ (Mathlib, `Ideal.dvd_iff_le`).
- [Absolute norm of an ideal](../../../RingTheory/dedekind-domains/ideal-absolute-norm.md): $|\mathcal O_K/\mathcal N|$ is the absolute norm, which is multiplicative (Mathlib, `map_mul` for the monoid homomorphism `Ideal.absNorm`).
- [Distinct maximal ideals are pairwise comaximal](../../../RingTheory/commutative-rings/ideals-and-ideal-operations/operations-on-ideals/distinct-maximal-ideals-are-comaximal.md): distinct nonzero primes of $\mathcal O_K$, which are maximal, are comaximal.
- [Powers of comaximal ideals are comaximal](../../../RingTheory/commutative-rings/ideals-and-ideal-operations/operations-on-ideals/powers-of-comaximal-ideals-are-comaximal.md): powers of comaximal ideals are comaximal.
- [For comaximal ideals the product equals the intersection](../../../RingTheory/commutative-rings/ideals-and-ideal-operations/operations-on-ideals/comaximal-product-equals-intersection.md): for comaximal ideals the product is the intersection, so $\mathcal N\subseteq P_p\cap\bar P_p=p\mathcal O_K$ when both divide $\mathcal N$.
- [Chinese remainder theorem for pairwise comaximal ideals](../../../RingTheory/commutative-rings/ideals-and-ideal-operations/operations-on-ideals/chinese-remainder-theorem-for-rings.md): $\mathcal O_K/\prod_pQ_p^{e_p}\cong\prod_p\mathcal O_K/Q_p^{e_p}$ for pairwise comaximal factors.
- The sum of two nonzero ideals of a Dedekind domain is the product of their common prime powers with the smaller exponents (Mathlib, `Ideal.sup_eq_prod_inf_factors`).
- [First isomorphism theorem for commutative rings](../../../RingTheory/commutative-rings/ideals-and-ideal-operations/operations-on-ideals/first-isomorphism-theorem-for-rings.md): the image of $\mathbb Z\to\mathcal O_K/Q^e$ is $\mathbb Z/(Q^e\cap\mathbb Z)$; the ideal $Q^e\cap\mathbb Z$ of $\mathbb Z$ is $d_0\mathbb Z$ for a positive generator $d_0$; it contains $p^e$, so $d_0\mid p^e$ and $d_0=p^k$ with $k\le e$ (Mathlib, `Nat.dvd_prime_pow`), and it does not contain $p^{e-1}$, so $k=e$ and it is $p^e\mathbb Z$; the image has $p^e$ elements, as many as $\mathcal O_K/Q^e$, and the canonical map from $\mathbb Z$ is onto.
- A quotient of a cyclic additive group is cyclic, and the quotient map $\mathcal O_K/\mathcal N\to\mathcal O_K/p\mathcal O_K$ for $\mathcal N\subseteq p\mathcal O_K$ is onto (Mathlib, `isAddCyclic_of_surjective`, `Ideal.Quotient.factor_surjective`); an abelian group of order $p^2$ killed by $p$ is not cyclic (plain text).
- $\mathbb Z/N\mathbb Z\cong\prod_p\mathbb Z/p^{e_p}\mathbb Z$, and the Chinese remainder theorem for the finite family of pairwise coprime moduli $p^{e_p}$ identifies $\mathbb Z/N\mathbb Z$ with the product (Mathlib, `ZMod.prodEquivPi`, `ZMod.prodEquivPi_apply`), and every class modulo $N$ comes from an integer (Mathlib, `ZMod.intCast_surjective`), so every tuple of residues lifts to one integer, so $\mathbb Z\to\prod_p\mathcal O_K/Q_p^{e_p}\cong\mathcal O_K/\mathcal N$ is onto.
- Conjugation is a ring automorphism of $\mathcal O_K$, so it preserves products of ideals (Mathlib, `Ideal.map_mul`); and as $\gcd(d,N/d)=1$, each full prime power $p^{e_p}$ of $N$ divides exactly one of $d$ and $N/d$ (plain text).

## Expansion

- Formalize the statement, derived here.

## Sources

The lemma is derived here. The references use these ideals and the splitting condition.

- B. H. Gross and D. B. Zagier, *Heegner points and derivatives of $L$-series*, Invent. Math. 84 (1986), 225–320,
  Chapter II, §1, p. 235 (not read; unverified): the ideals of item 1, as the primitive ideals of norm $N$ for a discriminant prime to $N$.
- H. Darmon, *Rational points on modular elliptic curves*, CBMS Regional Conference Series in Mathematics 101,
  American Mathematical Society, 2004; author's version,
  <https://www.math.mcgill.ca/darmon/pub/Articles/Research/36.NSF-CBMS/chapter.pdf>, cited by the page numbers
  printed in that version: Proposition 3.8, p. 35, which relates ring homomorphisms from an order to
  $\mathbb{Z}/N\mathbb{Z}$ to the splitting of the primes dividing $N$.
