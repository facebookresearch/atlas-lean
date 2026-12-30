# One-step cluster exchanges over a coefficient group ring

Let $D=\mathbb Z[\mathbb P]$ for a torsion-free abelian group $\mathbb P$ written multiplicatively. Fix an integer $n\geq 1$ and an ambient field $\mathcal F$ isomorphic to a rational function field in $n$ independent variables over $\operatorname{Frac}(D)$.

Take a BFZ seed $\Sigma=(\mathbf x,\mathbf p,B)$ in $\mathcal F$. The cluster $\mathbf x=(x_1,\ldots,x_n)$ is a transcendence basis over $\operatorname{Frac}(D)$. The tuple $\mathbf p$ gives a pair $(p_j^+,p_j^-)\in\mathbb P^2$ for each $j$. The $n\times n$ integer matrix $B=(b_{ij})$ is sign-skew-symmetric: for each $i,j$, the entries $b_{ij}$ and $b_{ji}$ are either both zero or of opposite signs.

For $1\leq j\leq n$, the **exchange polynomial** in $D[x_1,\ldots,x_n]$ uses column $j$ of $B$:

$$
P_j(\mathbf x)=p_j^+\prod_{b_{ij}>0}x_i^{b_{ij}}+p_j^-\prod_{b_{ij}<0}x_i^{-b_{ij}}.
$$

The **adjacent cluster** $\mathbf x^{(j)}$ keeps $x_i$ for $i\ne j$ and replaces $x_j$ by its exchange partner $x'_j$ in $\mathcal F$:

$$
x_jx'_j=P_j(\mathbf x),\qquad x'_j=\frac{P_j(\mathbf x)}{x_j}.
$$

This specifies the cluster without choosing the coefficient tuple of a new seed.

## Depends on

- [BFZ seed data](coefficient-ring-and-seed-data/bfz-seed.md)
- [Ambient field for a BFZ seed](coefficient-ring-and-seed-data/ambient-field.md)
- [Fraction classes of an integral domain form a field](../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md)
- [Purely transcendental extension](../../../FieldTheory/transcendental-extensions/transcendence-bases-and-transcendence-degree/purely-transcendental-extension.md)
- [Transcendence basis](../../../FieldTheory/transcendental-extensions/transcendence-bases-and-transcendence-degree/transcendence-basis.md)
- [Torsion-free abelian group](../../../GroupTheory/abelian-groups/direct-sum-cancellation-for-torsion-free-abelian/is-torsion-free-add-group.md)
- [Multivariate polynomials over a commutative semiring](../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)

## Proof depends on

None; this page defines the object.

## Related results

- [Seed mutation without frozen variables](../seed-mutation-and-the-laurent-phenomenon/seed-mutation.md), for the coefficient-free case.
- [Initial cluster of the ambient field](../seed-mutation-and-the-laurent-phenomenon/initial-cluster.md), for the ambient coordinates in the coefficient-free case.

## Sources

- A. Berenstein, S. Fomin and A. Zelevinsky, [*Cluster algebras III: Upper bounds and double Bruhat cells*](https://arxiv.org/pdf/math/0305434v3), arXiv:math/0305434v3 (21 January 2004), §1.1, pp. 2–3, especially (1.1)–(1.3), and §1.2, Definition 1.3, p. 4, for the separate coefficient rule in a seed mutation. Published in *Duke Mathematical Journal* 126 (2005), 1–52.
- S. Fomin and A. Zelevinsky, [*Cluster algebras I: Foundations*](https://arxiv.org/pdf/math/0104151v1), *Journal of the American Mathematical Society* 15 (2002), 497–529. In arXiv:math/0104151v1, §2, p. 6, the exchange polynomial and the quotient in (2.9).
