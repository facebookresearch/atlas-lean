# Rings of integers are first-order definable in non-big Galois towers over number fields

A field of algebraic numbers is *big* if, for every positive integer $n$, it contains a number field whose degree over $\mathbb{Q}$ is divisible by $n$. Let $M$ be a field of algebraic numbers that is not big and is either a Galois extension of a number field or the union of a tower $F_1 \subseteq F_2 \subseteq \cdots$ of number fields with each $F_{i+1}/F_i$ Galois. Then the ring of integers $\mathcal{O}_M$ is first-order definable in the field $M$, in the language of rings, allowing finitely many parameters from $M$. Here $\mathcal O_M$ is the integral closure of $\mathbb Z$ in $M$. The same holds for a union of a tower of extensions of degree at most $d$, for the compositum of all extensions of degree at most $d$ of a number field ($d \ge 2$), and for the closure of a number field under $n$-th roots or under $2n$-th roots of its positive real elements in a fixed algebraic closure inside $\mathbb C$, for $n\ge 1$.

Mazur, Rubin and Shlapentokh derive this from Shlapentokh's definability theorem for fields that are uniformly $p$-bounded for some prime $p$, noting that the fields listed are uniformly $p$-bounded for some $p$ (for any $p > d$ in the degree-$d$ cases and any $p > 2n$ for the root closures).

## Depends on

- [Integral closure of ℤ in a field and the ring of integers of a number field](../number-fields-embeddings/ring-of-integers.md)
- [Complete theory of a first-order structure](../../../Logic/first-order-logic/theory-of-structure.md)

## Proof depends on

The prerequisites to separate are described under Expansion.

## Expansion

A good expansion adds a page for uniformly $p$-bounded fields and Shlapentokh's first-order definition of their rings of integers (A. Shlapentokh, "First-order decidability and definability of integers in infinite algebraic extensions of the rational numbers", Israel J. Math. 226 (2018), no. 2, 579–633, cited by the source as [Shl18], where the term "$q$-bounded" is used), and verifies the local degree hypotheses in the five cases. In the arXiv copy [1307.0743](https://arxiv.org/abs/1307.0743), see Definition 4.2 for completely and hereditarily bounded primes, Theorem 5.10 for the defining theorem and the examples in Section 6 for Galois or bounded finite steps.

## Sources

- Barry Mazur, Karl Rubin and Alexandra Shlapentokh, *Defining $\mathbb{Z}$ using unit groups*, Acta Arith. 214 (2024), 235–255, https://doi.org/10.4064/aa230505-6-6; read in [arXiv:2303.02521v3](https://arxiv.org/abs/2303.02521v3) (the proof of Corollary 1.10 in Section 1.5, with Definitions 1.8 and 1.9).
