# Stability of almost projective positive contractions

There is a universal constant $K>0$ with the following property. Let $(M,\tau)$ be a [tracial von Neumann algebra](tracial-von-neumann-algebras.md), with $\|x\|_2=\sqrt{\tau(x^*x)}$. Fix an integer $m\ge 1$ and real numbers $\varepsilon,\delta\in[0,1]$. Suppose $a_1,\ldots,a_m\in M$ satisfy $0\le a_j\le 1$ for every $j$ and

$$
\left\|1-\sum_{j=1}^m a_j\right\|_2\le\varepsilon,
\qquad
1-\tau\left(\sum_{j=1}^m a_j^2\right)\le\delta.
$$

Then there is a [projective measurement](../../states-and-measurements-on-operator-algebras/algebraic-measurements-and-agreement.md) in $M$, that is, a family $q_1,\ldots,q_m$ with $q_j=q_j^*=q_j^2$ and $\sum_{j=1}^m q_j=1$, such that

$$
\sum_{j=1}^m \|a_j-q_j\|_2^2\le K(\varepsilon+\delta).
$$

## Depends on

- [Tracial von Neumann algebras](tracial-von-neumann-algebras.md)
- [Measurements and projective measurements](../../states-and-measurements-on-operator-algebras/algebraic-measurements-and-agreement.md)

## Proof depends on

- [Positive and negative parts of a self-adjoint element](../../../../Analysis/operator-algebras/banach-algebras-and-functional-calculus/self-adjoint-elements-as-differences-of-positive/subtracting-the-negative-part-from-the-positive.md)
- [Square root by the continuous functional calculus](../../../../Analysis/operator-algebras/banach-algebras-and-functional-calculus/powers-and-square-roots-of-positive-operators/sqrt.md)
- [Cauchy–Schwarz for the state-dependent seminorm](../../states-and-measurements-on-operator-algebras/norm-map-star-mul-le-state-seminorm.md)
- [Orthogonalization for normal states](orthogonalization-for-normal-states.md)

## Sources

- L. Mančinska, P. Spaas, T. Spirig and M. Vernooij, *Gap-preserving reductions and RE-completeness of independent set games*, FOCS 2025, pp. 1074–1090, doi:10.1109/FOCS63196.2025.00056; read as arXiv:2505.05253v2, §2.1 (traces and the two-norm) and §4, Theorem 4.1 and its proof, pp. 16–18.
