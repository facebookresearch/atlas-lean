# The Kock–Lawvere axiom for D_k

Let $\mathcal E$ be cartesian closed with finite limits, and let $R$ be a commutative ring
object. For each integer $k\geq1$, define the polynomial-evaluation morphism

$$
\alpha_k:R^{k+1}\longrightarrow R^{D_k},
\qquad \alpha_k(a_0,\ldots,a_k)(d)=\sum_{i=0}^{k}a_i d^i.
$$

**Axiom $1'$** says that $\alpha_k$ is an isomorphism for every $k\geq1$. Equivalently, for
every parameter object $T$ and morphism $F:T\times D_k\to R$, there are unique coefficients
$a_0,\ldots,a_k:T\to R$ with

$$
F(t,d)=\sum_{i=0}^{k}a_i(t)d^i.
$$

In particular $a_0(t)=F(t,0)$, and the case $k=1$ is the ordinary Kock–Lawvere axiom.
The coefficients and equality are natural under every change of parameters. This is uniqueness
of a polynomial of degree at most $k$, not merely existence of an unspecified polynomial.

The axiom is a predicate on a commutative ring object. Taylor formulae with factorial denominators
add the $\mathbb Q$-algebra hypothesis used in §I.3.

## Depends on

- [Higher-order infinitesimal objects](higher-order-infinitesimals.md)
- [The Kock–Lawvere axiom](../the-kock-lawvere-axiom/kock-lawvere-axiom.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.3, Axiom $1'$; §I.16 after Axiom $1^W_{k_0}$ identifies
  the same polynomial axiom using $k_0[X]/(X^{k+1})$ over an external commutative base ring $k_0$.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
