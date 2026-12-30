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

## Expansion

A good expansion states:

- an ideal with quotient $\mathbb{Z}/N\mathbb{Z}$ has norm $N$ and is not divisible by both primes above any $p \mid N$, since
  $\mathcal{O}_K/p\mathcal{O}_K$ is not cyclic;
- $\mathcal{O}_K/Q^e \cong \mathbb{Z}/p^e\mathbb{Z}$ for a prime $Q$ above a split prime $p$, and the product over $p \mid N$ by the Chinese remainder
  theorem;
- $\mathcal{N} + d\mathcal{O}_K$ is the part of $\mathcal{N}$ at the primes dividing $d$, which gives items 2 and 3.

## Depends on

- [Decomposition of rational primes in a quadratic field](../../algebraic-number-theory/quadratic-fields/ideals-and-orders-in-quadratic-fields/quadratic-field-prime-decomposition.md), for the primes that split and their two prime factors

## Proof depends on

- [Decomposition of rational primes in a quadratic field](../../algebraic-number-theory/quadratic-fields/ideals-and-orders-in-quadratic-fields/quadratic-field-prime-decomposition.md), for the norm $p$ of the primes above a split $p$
- [Unique factorisation of ideals in a Dedekind domain](../../../RingTheory/dedekind-domains/ideal-unique-factorization.md)
- [Absolute norm of an ideal](../../../RingTheory/dedekind-domains/ideal-absolute-norm.md), for $|\mathcal{O}_K/\mathcal{N}|$ and its multiplicativity

## Sources

The lemma is derived here. The references use these ideals and the splitting condition.

- B. H. Gross and D. B. Zagier, *Heegner points and derivatives of $L$-series*, Invent. Math. 84 (1986), 225–320,
  Chapter II, §1, p. 235 (not read; unverified): the ideals of item 1, as the primitive ideals of norm $N$ for a discriminant prime to $N$.
- H. Darmon, *Rational points on modular elliptic curves*, CBMS Regional Conference Series in Mathematics 101,
  American Mathematical Society, 2004; author's version,
  <https://www.math.mcgill.ca/darmon/pub/Articles/Research/36.NSF-CBMS/chapter.pdf>, cited by the page numbers
  printed in that version: Proposition 3.8, p. 35, which relates ring homomorphisms from an order to
  $\mathbb{Z}/N\mathbb{Z}$ to the splitting of the primes dividing $N$.
