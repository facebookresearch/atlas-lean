# Hilbert's tenth problem over rings of differential polynomials is undecidable

For every differential field $K$ with one derivation, no algorithm decides whether a finite system of polynomial equations with coefficients in $\mathbb{Q}[\partial]$ or $\mathbb{F}_p[\partial]$ has a solution in the ring $K[\partial]$ of differential operators.

**Setting (Eggink).** A *derivation* on a commutative ring $R$ is an additive map $\frac{d}{dx} : R \to R$ with $\frac{d}{dx}(rs) = r \frac{d}{dx}(s) + s \frac{d}{dx}(r)$. A *differential field* $(K, \frac{d}{dx})$ is a field with a derivation, and its *field of constants* $C$ consists of the elements killed by that derivation. The ring of *differential polynomials* $K[\partial]$ consists of polynomials $\sum_i a_i\partial^i$ with coefficients in $K$, with the usual addition and the multiplication determined by $\partial a = a\partial + \frac{d}{dx}(a)$ for $a \in K$. *Hilbert's tenth problem over $R$ with ring of coefficients $R_0$* asks for an algorithm that decides, given a finite system of polynomial equations in noncommuting variables with coefficients in a computable subring $R_0 \subseteq R$, whether it has a solution in $R$.

**Theorem (Eggink).** Let $(K, \frac{d}{dx})$ be a differential field. Then Hilbert's tenth problem over $K[\partial]$ with ring of coefficients $\mathbb{Q}[\partial]$ (characteristic $0$) or $\mathbb{F}_p[\partial]$ (characteristic $p$) has a negative answer (Theorem 1.2.5 of arXiv:2410.03485v1).

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Ring with identity](../../../Algebra/rings-and-fields/ring-with-identity.md)
- [Univariate skew-polynomial Ore ring](../../../Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/skew-polynomial-ore-ring.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Polynomial rings over integral domains are existentially undecidable](../../../NumberTheory/function-fields/undecidability-in-function-fields/polynomial-rings-are-existentially-undecidable.md)

## Remarks

The source's claims beyond the statement above. Eggink states: "Let $K$ be a differential field with field of constants $C$. Hilbert's tenth problem has a negative answer over $K(\partial_1,\ldots,\partial_k)$ with ring of coefficients $\mathbb{Q}(\partial_1,\ldots,\partial_k)$ if $C = \mathbb{R}$ or if $C = \mathbb{C}$ and $k \geq 2$" (Theorem 1.2.6 of arXiv:2410.03485v1), where "The ring $K(\partial_1,\ldots,\partial_k)$ is the left division ring of fractions of $K[\partial_1,\ldots,\partial_k]$" (Definition 1.2.4).

## Sources

- A. Eggink, "Hilbert's tenth problem for some noncommutative rings", *Annals of Pure and Applied Logic* 177(8), 2026, article 103745, doi:[10.1016/j.apal.2026.103745](https://doi.org/10.1016/j.apal.2026.103745); read as arXiv:2410.03485v1 ([arXiv](https://arxiv.org/abs/2410.03485v1)), whose numbering is used: the definitions and Theorems 1.2.5 and 1.2.6 of the introduction, and their proofs in Section 7.
