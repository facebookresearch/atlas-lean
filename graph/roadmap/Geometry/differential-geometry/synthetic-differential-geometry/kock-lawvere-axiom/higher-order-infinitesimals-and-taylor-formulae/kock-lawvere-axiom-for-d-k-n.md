# The Kock–Lawvere axiom for D_k(n)

Let $\mathcal E$ be cartesian closed with finite limits, and let $R$ be a commutative ring
object. For $k,n\geq1$, let
$M_{k,n}=\{\alpha\in\mathbb N^n\mid |\alpha|\leq k\}$, a finite set of multi-indices.
Define

$$
\alpha_{k,n}:\prod_{\alpha\in M_{k,n}}R\longrightarrow R^{D_k(n)},
\qquad (a_\alpha)_\alpha\longmapsto
\left[d\longmapsto\sum_{|\alpha|\leq k}a_\alpha d^\alpha\right].
$$

**Axiom $1''$** says that every one of these canonical morphisms is an isomorphism. Equivalently,
every morphism $T\times D_k(n)\to R$, for every parameter object $T$, has a unique polynomial
expression of total degree at most $k$ with coefficients $T\to R$. The uniqueness concerns all
coefficients, and is uniform under change of parameters.

For $n=1$ this is the family of maps of Axiom $1'$, and for $k=n=1$ it is Axiom 1.
The axiom concerns the mixed-product locus $D_k(n)$, not the rectangular product $(D_k)^n$.
It is a further axiom; Axiom $1'$ alone is not asserted to imply it.

## Depends on

- [Higher-order infinitesimal objects](higher-order-infinitesimals.md)
- [Axiom 1' for D_k](kock-lawvere-axiom-for-d-k.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.6, Axiom $1''$ after Proposition 6.1; §I.16,
  Exercise 16.1 identifies its Weil algebra.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
