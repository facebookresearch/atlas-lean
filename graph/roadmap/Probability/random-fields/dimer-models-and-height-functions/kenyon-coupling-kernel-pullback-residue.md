# Boundary values and residue of Kenyon’s pulled-back kernels

Let $U,V\subset\mathbb C$ be bounded smooth Jordan domains with marked boundary points $b_U,b_V$. Let $f:U\to V$ be a conformal bijection whose boundary extension takes $b_U$ to $b_V$. Fix $z\in U$. For $j\in\{0,1\}$ pull back the [normalized kernel](kenyon-discrete-harmonic-coupling-function-asymptotics.md) of $V$ in both arguments:

$$
G_j(w)=F_j^V(f(z),f(w)),\qquad w\in U\setminus\{z\}.
$$

The functions $G_0$ and $G_1$ are holomorphic on $U\setminus\{z\}$ and extend continuously to $\partial U$. They vanish at $b_U$, with $\operatorname{Re}G_0=0$ and $\operatorname{Im}G_1=0$ on all of $\partial U$. At $w=z$ each has a simple pole with residue

$$
\operatorname{Res}_{w=z} G_j(w)=\frac{1}{\pi f'(z)}.
$$

## Depends on

- [Normalized coupling kernels on a marked domain](kenyon-discrete-harmonic-coupling-function-asymptotics.md)
- [Jordan curves in the plane](../../../Dynamics/complex-dynamics/parameter-space-of-cubic-polynomials/is-jordan-curve.md)
- [Biholomorphic maps between open sets of the plane](../../../Analysis/complex-analysis/geometric-function-theory/riemann-mapping-theorem/is-biholomorphic-on.md)
- [Holomorphic function](../../../Analysis/complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)
- [Complex derivative at a point](../../../Analysis/complex-analysis/cauchy-theory/cauchy-riemann-equations/complex-derivative.md)
- [Isolated singularities and poles](../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/isolated-singularity-and-its-types.md)
- [Pole multiplicity](../../../Analysis/special-functions/elliptic-functions/pole-sets-and-elliptic-order-of-meromorphic-elli/pole-multiplicity.md)
- [Residue of a function at a point](../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/residue.md)

## Proof depends on

- [Boundary data and pole normalization of the kernels on the target domain](kenyon-discrete-harmonic-coupling-function-asymptotics.md)
- [An injective holomorphic map has nonvanishing derivative](../../../Analysis/complex-analysis/geometric-function-theory/injective-holomorphic-maps/deriv-ne-zero-of-inj-on.md)
- [Residue at a simple pole](../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residues/residue-at-a-removable-singularity-or-a-pole.md)

## Sources

- R. Kenyon, *Conformal invariance of domino tiling*, Ann. Probab. 28 (2000), 759–795. Numbering and pages follow the [author version, arXiv:math-ph/9910002v1](https://arxiv.org/pdf/math-ph/9910002v1): §5.3, p. 14 (boundary conditions with one boundary component), Proposition 15 on p. 17 and the pullback residues in its proof on p. 18.
