# Uniqueness of the normalized pullbacks of Kenyon’s kernels

Let $f:U\to V$ be a conformal bijection between bounded smooth Jordan domains in $\mathbb C$ whose boundary extension sends the marked point $b_U\in\partial U$ to $b_V\in\partial V$. Fix $z\in U$, write $f'(z)=\alpha+i\beta$ with $\alpha,\beta\in\mathbb R$, and let $G_j(w)=F_j^V(f(z),f(w))$ be the [pulled-back kernels](kenyon-coupling-kernel-pullback-residue.md) for $j=0,1$.

Consider functions $h$ holomorphic on $U\setminus\{z\}$ with a simple pole of residue $1/\pi$ at $z$, extending continuously to $\partial U$ and satisfying $h(b_U)=0$.

- With $\operatorname{Re}h=0$ on $\partial U$, the unique such function is $F_0^U(z,\cdot)=\alpha G_0+i\beta G_1$.
- With $\operatorname{Im}h=0$ on $\partial U$, the unique such function is $F_1^U(z,\cdot)=i\beta G_0+\alpha G_1$.

## Depends on

- [Normalized coupling kernels on a marked domain](kenyon-discrete-harmonic-coupling-function-asymptotics.md)
- [Pulled-back kernels](kenyon-coupling-kernel-pullback-residue.md)
- [Jordan curves in the plane](../../../Dynamics/complex-dynamics/parameter-space-of-cubic-polynomials/is-jordan-curve.md)
- [Biholomorphic maps between open sets of the plane](../../../Analysis/complex-analysis/geometric-function-theory/riemann-mapping-theorem/is-biholomorphic-on.md)
- [Holomorphic function](../../../Analysis/complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)
- [Complex derivative at a point](../../../Analysis/complex-analysis/cauchy-theory/cauchy-riemann-equations/complex-derivative.md)
- [Isolated singularities and poles](../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/isolated-singularity-and-its-types.md)
- [Pole multiplicity](../../../Analysis/special-functions/elliptic-functions/pole-sets-and-elliptic-order-of-meromorphic-elli/pole-multiplicity.md)
- [Residue of a function at a point](../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/residue.md)

## Proof depends on

- [Boundary values and residue of Kenyon’s pulled-back kernels](kenyon-coupling-kernel-pullback-residue.md)
- [Uniqueness in the two marked boundary value problems](kenyon-discrete-harmonic-coupling-function-asymptotics.md)

## Sources

- R. Kenyon, *Conformal invariance of domino tiling*, Ann. Probab. 28 (2000), 759–795. Numbering and pages follow the [author version, arXiv:math-ph/9910002v1](https://arxiv.org/pdf/math-ph/9910002v1): §5.3, p. 14 (kernel normalizations), proof of Theorem 13, pp. 15–16 (simply connected case and uniqueness), and proof of Proposition 15, p. 18 (both linear combinations).
