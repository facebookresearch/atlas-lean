# Hilbert's tenth problem over rings of differential polynomials is undecidable

For every differential field $K$ with one derivation, no algorithm decides whether a finite system of polynomial equations with coefficients in $\mathbb{Q}[\partial]$ or $\mathbb{F}_p[\partial]$ has a solution in the ring $K[\partial]$ of differential operators.

**Setting (Eggink).** A *derivation* on a commutative ring $A$ is an additive map $\frac{d}{dx} : A \to A$ with $\frac{d}{dx}(ab) = a \frac{d}{dx}(b) + b \frac{d}{dx}(a)$. A *differential field* is a field $K$ with pairwise commuting derivations $\frac{d}{dx_1}, \dots, \frac{d}{dx_k}$; its *field of constants* $C$ consists of the elements killed by all of them. The ring of *differential polynomials* $K[\partial_1, \dots, \partial_k]$ consists of polynomials $\sum_{\alpha} a_{\alpha}\partial^{\alpha}$ with coefficients in $K$, with the usual addition and the multiplication determined by $\partial_i\partial_j = \partial_j\partial_i$ and $\partial_i a = a\partial_i + \frac{d}{dx_i}(a)$ for $a \in K$. With one derivation this is written $K[\partial]$. *Hilbert's tenth problem over a ring $R$, not necessarily commutative, with ring of coefficients $R_0$* asks for an algorithm that decides, given a finite system of polynomial equations in noncommuting variables with coefficients in a computable subring $R_0 \subseteq R$, whether it has a solution in $R$.

**Theorem (Eggink).** Let $(K, \frac{d}{dx})$ be a differential field. Then Hilbert's tenth problem over $K[\partial]$ with ring of coefficients $\mathbb{Q}[\partial]$ (characteristic $0$) or $\mathbb{F}_p[\partial]$ (characteristic $p$) has a negative answer (Theorem 1.2.5 of arXiv:2410.03485v1).

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Ring with identity](../../../Algebra/rings-and-fields/ring-with-identity.md)
- [Univariate skew-polynomial Ore ring](../../../Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/skew-polynomial-ore-ring.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Hilbert's tenth problem over polynomial rings over integral domains is undecidable](../../../NumberTheory/function-fields/undecidability-in-function-fields/polynomial-rings-are-existentially-undecidable.md)

## Remarks

Eggink proves Theorem 1.2.5 through the injective $C$-algebra homomorphism $\phi : C[t] \to K[\partial]$ with $\phi(t) = \partial$. Theorem 7.1.2 computes its image as $\phi(C[t]) = C[\partial] = \{f \in K[\partial] \mid f\partial = \partial f\}$, making the image Diophantine and transferring Denef's negative answer.

The source's claims beyond the statement above. Eggink states: "Let $K$ be a differential field with field of constants $C$. Hilbert's tenth problem has a negative answer over $K(\partial_1,\ldots,\partial_k)$ with ring of coefficients $\mathbb{Q}(\partial_1,\ldots,\partial_k)$ if $C = \mathbb{R}$ or if $C = \mathbb{C}$ and $k \geq 2$" (Theorem 1.2.6 of arXiv:2410.03485v1), where "The ring $K(\partial_1,\ldots,\partial_k)$ is the left division ring of fractions of $K[\partial_1,\ldots,\partial_k]$" (Definition 1.2.4).

## Sources

- A. Eggink, "Hilbert's tenth problem for some noncommutative rings", *Annals of Pure and Applied Logic* 177(8), 2026, article 103745, doi:[10.1016/j.apal.2026.103745](https://doi.org/10.1016/j.apal.2026.103745); read as arXiv:2410.03485v1 ([arXiv](https://arxiv.org/abs/2410.03485v1)), whose numbering is used: Definitions 1.2.3 and 1.2.4, Theorems 1.2.5 and 1.2.6, and Theorem 7.1.2 with its proof.
