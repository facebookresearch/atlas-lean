# The associated graded ring of a regular local ring is a polynomial ring

Let $(R, \mathfrak m, \kappa)$ be a [regular local ring](regular-local-ring.md) of dimension
$d$. Then the graded ring

$$
\operatorname{gr}_{\mathfrak m}(R) = \bigoplus_{n \ge 0} \mathfrak m^n/\mathfrak m^{n+1}
$$

is isomorphic, as a graded $\kappa$-algebra, to the polynomial ring $\kappa[X_1, \ldots, X_d]$
with each $X_i$ in degree $1$: for a regular system of parameters $x_1, \ldots, x_d$, there is such an
isomorphism sending each $X_i$ to the class of $x_i$ in $\mathfrak m/\mathfrak m^2$.

## Proof sketch

The classes of a regular system of parameters $x_1, \ldots, x_d$ generate
$\operatorname{gr}_{\mathfrak m}(R)$, so it is a quotient of $\kappa[X_1, \ldots, X_d]$. A
nonzero kernel would make $n \mapsto \dim_\kappa \mathfrak m^n/\mathfrak m^{n+1}$ a numerical
polynomial of degree less than $d - 1$, contradicting the
[dimension theorem](../graduate-commutative-algebra/filtrations-and-hilbert-functions/dimension-theorem.md).

## Expansion

A good expansion of this node links, under Depends on, each notion its statement is built from that has no page of its own: multivariate polynomial rings; graded rings and graded modules. It also links, under Proof depends on, the results its proof uses that have no page of their own: that the quotient of $k[X_1, \ldots, X_d]$ by a nonzero graded ideal has Hilbert polynomial of degree less than $d - 1$ (Stacks Lemma 10.58.10).

## Depends on

- [Regular local ring](regular-local-ring.md)

## Proof depends on

- [Dimension theorem for Noetherian local rings](../graduate-commutative-algebra/filtrations-and-hilbert-functions/dimension-theorem.md)
- [Hilbert polynomial of a finitely generated graded module](../graduate-commutative-algebra/filtrations-and-hilbert-functions/hilbert-polynomial-graded-module.md)

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.106 (Regular local rings), Lemma 10.106.1 and its proof, <https://stacks.math.columbia.edu/tag/00NN>.
- The Stacks Project, version a04446e (28 July 2026), Section 10.58 (Noetherian graded rings), Lemma 10.58.10, <https://stacks.math.columbia.edu/tag/00JV>.
