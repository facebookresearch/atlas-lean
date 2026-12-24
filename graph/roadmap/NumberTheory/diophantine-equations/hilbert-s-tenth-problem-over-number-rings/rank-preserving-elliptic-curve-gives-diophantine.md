# An elliptic curve that keeps its positive rank makes a ring of integers Diophantine in a larger one

Let $L/F$ be an extension of number fields. If some elliptic curve over $F$ has the same positive rank over $L$ as over $F$, then $\mathcal{O}_F$ is Diophantine over $\mathcal{O}_L$; so if $\mathbb{Z}$ is Diophantine over $\mathcal{O}_F$, Hilbert's tenth problem over $\mathcal{O}_L$ is undecidable.

Let $F \subseteq L$ be number fields with rings of integers $\mathcal{O}_F \subseteq \mathcal{O}_L$. Suppose that there is an elliptic curve $E$ defined over $F$ with

$$
\operatorname{rk} E(L) = \operatorname{rk} E(F) > 0 .
$$

Then:

1. $\mathcal{O}_F$ is a Diophantine subset of $\mathcal{O}_L$.
2. If moreover $\mathbb{Z}$ is Diophantine over $\mathcal{O}_F$, then $\mathbb{Z}$ is Diophantine over $\mathcal{O}_L$, and Hilbert's tenth problem over $\mathcal{O}_L$ (polynomials with coefficients in $\mathcal{O}_L$, solutions in $\mathcal{O}_L$) is undecidable.

Conventions: the common rank may be any positive integer, not only $1$; the rank over $L$ is that of the base change of $E$ to $L$. Clause 2 follows from clause 1 because Diophantine definitions compose and because Hilbert's tenth problem over $\mathbb{Z}$ is undecidable.

## Depends on

- [Hilbert's tenth problem over a ring](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md)
- [Mordell–Weil rank of an elliptic curve](../../arithmetic-geometry/mordell-weil-rank-of-an-elliptic-curve.md)
- [Integral closure of ℤ in a field and the ring of integers of a number field](../../algebraic-number-theory/number-fields-embeddings/ring-of-integers.md)
- [Diophantine subsets of a ring](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/is-diophantine-set.md)
- [Field](../../../Algebra/rings-and-fields/field.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [The halting problem is undecidable by multi-stack machines](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md)
- [Normal subgroup](../../../GroupTheory/group-basics/normal-subgroup.md)
- [Index of a subgroup](../../../GroupTheory/group-basics/cosets-index-and-normality/subgroup-index.md)
- [Multiplying by the index lands in a normal additive subgroup](../../../GroupTheory/orders-and-spectra/orders-of-group-elements/nsmul-index-mem.md)

## Expansion

This extends Poonen's criterion, which needs rank exactly one over both fields, to an arbitrary common positive rank. Since $E(F)$ has finite index in $E(L)$, a fixed multiple of every point of $E(L)$ lies in $E(F)$, and Shlapentokh uses the divisibility properties of the denominators of coordinates of multiples of points, together with the weak vertical method, to cut out existentially a subset of $\mathcal{O}_L$ lying in $\mathcal{O}_F$ and large enough to define $\mathcal{O}_F$. For clause 2, compose a Diophantine definition of $\mathbb{Z}$ over $\mathcal{O}_F$ with that of $\mathcal{O}_F$ over $\mathcal{O}_L$; integer solvability of an equation over $\mathbb{Z}$ then reduces to solvability of an equation over $\mathcal{O}_L$. Most recent proofs of undecidability over specific families of number fields, such as $\mathbb{Q}(\zeta_3, \sqrt[3]{p})$, apply this criterion with $F$ a field over which $\mathbb{Z}$ is already known to be Diophantine. A good expansion links Shlapentokh's proof of clause 1: the divisibility properties of the denominators of coordinates of multiples of points and the weak vertical method.

## Sources

- Alexandra Shlapentokh, *Elliptic curves retaining their rank in finite extensions and Hilbert's tenth problem for rings of algebraic numbers*, Trans. Amer. Math. Soc. 360 (2008), no. 7, 3541–3555, https://doi.org/10.1090/S0002-9947-08-04302-x; the statement as recalled in Theorem 1.2 of the version of the second source read.
- Somnath Jha, Debanjana Kundu and Dipramit Majumdar, *Hilbert's 10th problem via Mordell curves*, Canad. Math. Bull. 68 (2025), no. 3, 939–949, https://doi.org/10.4153/s0008439525000219; the statement is recalled, with attribution, as Theorem 1.2 of arXiv:2412.04253v2.
