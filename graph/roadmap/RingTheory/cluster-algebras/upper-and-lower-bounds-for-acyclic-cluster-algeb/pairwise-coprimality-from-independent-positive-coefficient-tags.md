# Pairwise coprimality from independent positive coefficient tags

Let $\mathbb P$ be a torsion-free abelian group written multiplicatively and put
$D=\mathbb Z[\mathbb P]$. Let $\Sigma=(\mathbf x,\mathbf p,B)$ be a totally mutable
BFZ seed of rank $n\ge 1$ in an ambient field $\mathcal F$ over $\operatorname{Frac}(D)$.
Write $\mathbf x=(x_1,\ldots,x_n)$, $\mathbf p=((p_i^+,p_i^-))_{i=1}^n$ and
$B=(b_{ji})$.

Adjoin indeterminates $t_1,\ldots,t_n$ algebraically independent over $\mathcal F$.
Write $\mathbb P[t]$ for the direct product of $\mathbb P$ with the free abelian group
on the $t_i$, so

$$
D_t=\mathbb Z[\mathbb P[t]]=D[t_1^{\pm1},\ldots,t_n^{\pm1}].
$$

In $\mathcal F(t_1,\ldots,t_n)$ keep the same cluster and exchange matrix and replace
each coefficient pair by $(p_i^+t_i,p_i^-)$. The resulting data form a totally mutable
BFZ seed $\Sigma[t]$, acyclic if and only if $\Sigma$ is acyclic.

The seed $\Sigma[t]$ is coprime. Explicitly, its exchange polynomials are

$$
P_i^t=p_i^+t_i\prod_{j:\,b_{ji}>0} x_j^{b_{ji}}
     +p_i^-\prod_{j:\,b_{ji} < 0} x_j^{-b_{ji}}.
$$

For distinct $i,j$, every common divisor of $P_i^t$ and $P_j^t$ in the ordinary
polynomial ring $D_t[x_1,\ldots,x_n]$ is a unit. The tags are invertible in this
ring, but the cluster variables are not. Coprimality here does not mean that the
two polynomials generate the unit ideal.

## Depends on

- [BFZ seed data](coefficient-ring-and-seed-data/bfz-seed.md)
- [Ambient field for a BFZ seed](coefficient-ring-and-seed-data/ambient-field.md)
- [One-step cluster exchanges over a coefficient group ring](one-step-exchanges.md)
- [Total mutability of a BFZ seed](total-mutability.md)
- [Coprimality of a seed's exchange polynomials](coprime-seed.md)
- [Acyclicity of a seed from its exchange matrix](acyclic-seed.md)

## Proof depends on

- [Transcendence basis](../../../FieldTheory/transcendental-extensions/transcendence-bases-and-transcendence-degree/transcendence-basis.md)
- [The matrix prefix criterion for seed mutations](matrix-prefix-criterion-for-seed-mutations.md)
- [The integer group ring of a torsion-free abelian group is a domain](../../../GroupTheory/group-rings/integral-group-ring-of-a-torsion-free-abelian-group.md)
- [Products of nonzero multivariate polynomials](../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/no-zero-divisors-in-polynomial-rings.md)
- [Natural degree of a product](../../../Algebra/polynomials/univariate-polynomial-arithmetic/natural-degree-of-a-product/statement.md): shift the least exponent in a Laurent variable to zero before taking degrees.

## Sources

- A. Berenstein, S. Fomin and A. Zelevinsky, *Cluster algebras III: Upper bounds and double Bruhat cells*, *Duke Mathematical Journal* 126 (2005), 1–52, in the numbering of arXiv:math/0305434v3, Section 7 (not read; unverified), for the passage from universal coefficients to given ones.

The assertion about the tagged seed is derived here.
