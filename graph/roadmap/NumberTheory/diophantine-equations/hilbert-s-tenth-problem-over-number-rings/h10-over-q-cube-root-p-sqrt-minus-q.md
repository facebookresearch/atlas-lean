# Hilbert's tenth problem is undecidable over the ring of integers of Q(∛p, √−q) for primes in explicit Chebotarev sets

There are explicit sets of primes $\mathcal{P}$ and $\mathcal{Q}$, defined by Chebotarev conditions and of densities $9/16$ and $7/48$, such that for all $p \in \mathcal{P}$ and $q \in \mathcal{Q}$, Hilbert's tenth problem over the ring of integers of $\mathbb{Q}(\sqrt[3]{p}, \sqrt{-q})$ is undecidable.

For primes $p$ and $q$ let $L_{p,q} = \mathbb{Q}(\sqrt[3]{p}, \sqrt{-q})$, a number field of degree $6$ over $\mathbb{Q}$, with ring of integers $\mathcal{O}_{L_{p,q}}$. A *Chebotarev set* of primes is a set $\mathcal{S}$ of primes for which there are a finite Galois extension $M/\mathbb{Q}$ and a conjugation-stable subset $C \subseteq \operatorname{Gal}(M/\mathbb{Q})$ such that, up to finitely many primes, $\mathcal{S} = \{p : \operatorname{Frob}_p \in C\}$; its density among the primes is $\#C / [M : \mathbb{Q}]$ by the Chebotarev density theorem.

**Theorem (Kundu–Lei–Sprung).** There are explicit Chebotarev sets of primes $\mathcal{P}$ and $\mathcal{Q}$, of densities $9/16$ and $7/48$ respectively, such that for all $p \in \mathcal{P}$ and $q \in \mathcal{Q}$, Hilbert's tenth problem over $\mathcal{O}_{L_{p,q}}$ is undecidable.

Conventions: Hilbert's tenth problem over $\mathcal{O}_{L_{p,q}}$ takes polynomials with coefficients in that ring; $p$ and $q$ range independently over $\mathcal{P}$ and $\mathcal{Q}$. This improves the densities $5/16$ and $1/12$ of an earlier theorem of García-Fritz and Pasten for the same family.

## Depends on

- [Hilbert's tenth problem over a ring](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md)
- [Integral closure of ℤ in a field and the ring of integers of a number field](../../algebraic-number-theory/number-fields-embeddings/ring-of-integers.md)
- [Density of a set](../../additive-number-theory/natural-and-logarithmic-density/has-density.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [An elliptic curve that keeps its positive rank makes a ring of integers Diophantine in a larger one](rank-preserving-elliptic-curve-gives-diophantine.md)
- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [The halting problem is undecidable by multi-stack machines](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md)
- [Coprime degrees give linear disjointness](../../../FieldTheory/extensions-and-closure/linearly-disjoint-field-extensions/coprime-degrees-give-linear-disjointness.md)
- [The degree of a linearly disjoint compositum](../../../FieldTheory/extensions-and-closure/linearly-disjoint-field-extensions/degree-of-a-linearly-disjoint-compositum.md)

## Expansion

The degree of $\mathbb{Q}(\sqrt[3]{p},\sqrt{-q})$ over $\mathbb{Q}$; the García-Fritz–Pasten rank criterion for integral Diophantineness (Kundu–Lei–Sprung, Proposition 3.1); Selmer group vanishing for the conductor-$557$ curve (Theorem 3.5); rank-one quadratic twists of Kriz and Li; Hilbert's tenth problem for rings of integers of number fields with exactly one complex place.

## Sources

- Debanjana Kundu, Antonio Lei and Florian Sprung, *Studying Hilbert's 10th problem via explicit elliptic curves*, Math. Ann. 390 (2024), no. 4, 5153–5183, https://doi.org/10.1007/s00208-024-02879-9; Theorem A of arXiv:2207.07021v1, proved there as Theorem 4.3.
- Natalia Garcia-Fritz and Hector Pasten, *Towards Hilbert's tenth problem for rings of integers through Iwasawa theory and Heegner points*, Math. Ann. 377 (2020), no. 3–4, 989–1013, https://doi.org/10.1007/s00208-020-01991-w, for the method and the earlier densities, as recalled in the introduction of the version of the first source read.
