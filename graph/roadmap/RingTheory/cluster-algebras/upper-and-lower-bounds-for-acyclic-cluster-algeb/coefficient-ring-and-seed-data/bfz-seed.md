# BFZ seed data

Let $n\ge 1$ be an integer and $\mathbb P$ a torsion-free abelian group written multiplicatively. Set $K=\operatorname{Frac}(\mathbb Z[\mathbb P])$. Take a BFZ ambient field $\mathcal F$ isomorphic over $K$ to the rational function field in $n$ independent variables.

A **seed** $\Sigma=(\mathbf x,\mathbf p,B)$ is represented by three pieces of data, all indexed by $1,\ldots,n$:

- The **cluster** $\mathbf x=\{x_1,\ldots,x_n\}$ is a transcendence basis of $\mathcal F$ over $K$.
- The **coefficient tuple** $\mathbf p$ assigns a pair $(p_j^+,p_j^-)\in\mathbb P^2$ to each $j$. There is no normalization condition on the pairs.
- The **exchange matrix** $B=(b_{ij})$ is an $n\times n$ integer matrix. It is sign-skew-symmetric: for every $i,j$, either $b_{ij}=b_{ji}=0$ or $b_{ij}b_{ji}<0$.

Simultaneously relabeling the variables, the coefficient pairs and both indices of the matrix represents the same seed.

## Depends on

- [Ambient field for a BFZ seed](ambient-field.md)
- [Fraction classes of an integral domain form a field](../../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md)
- [Purely transcendental extension](../../../../FieldTheory/transcendental-extensions/transcendence-bases-and-transcendence-degree/purely-transcendental-extension.md)
- [Torsion-free abelian group](../../../../GroupTheory/abelian-groups/direct-sum-cancellation-for-torsion-free-abelian/is-torsion-free-add-group.md)
- [Transcendence basis](../../../../FieldTheory/transcendental-extensions/transcendence-bases-and-transcendence-degree/transcendence-basis.md)

## Proof depends on

None; this defines the seed data and the convention for labels.

## Sources

- A. Berenstein, S. Fomin and A. Zelevinsky, [*Cluster algebras III: Upper bounds and double Bruhat cells*](https://arxiv.org/pdf/math/0305434v3), *Duke Mathematical Journal* 126 (2005), 1–52. In arXiv:math/0305434v3, §1.1, pp. 2–3, the definition of a seed, (1.1), the paragraph on relabeling and footnote 1.
