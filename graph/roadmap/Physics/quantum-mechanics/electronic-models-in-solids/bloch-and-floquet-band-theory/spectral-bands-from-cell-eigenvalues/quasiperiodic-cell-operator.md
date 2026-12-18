# Quasiperiodic Schrödinger cell operator

Let $d\ge 1$ be an integer, let $a_1,\ldots,a_d$ be a basis of $\mathbb R^d$, and let $\Gamma=\sum_{j=1}^d\mathbb Z a_j$. Set $Q=\{\sum_{j=1}^d t_j a_j:0<t_j<1\}$ and $\Gamma^*=\{p\in\mathbb R^d:p\cdot a\in2\pi\mathbb Z\text{ for every }a\in\Gamma\}$. Let $V:\mathbb R^d\to\mathbb R$ be smooth with $V(x+a)=V(x)$ for all $x\in\mathbb R^d$ and $a\in\Gamma$. For a class $k\in\mathbb R^d/\Gamma^*$, use any representative in the phase $e^{ik\cdot a}$, which is independent of the representative for $a\in\Gamma$. The cell operator $L(k)$ on complex $L^2(Q)$ with Lebesgue measure has as its domain the functions $f$ admitting an extension $u\in H^2_{\mathrm{loc}}(\mathbb R^d)$ with $u|_Q=f$ almost everywhere and $u(x+a)=e^{ik\cdot a}u(x)$ for almost every $x$, for every $a\in\Gamma$. Here $H^2_{\mathrm{loc}}$ means that the function and its weak derivatives through order two are locally square-integrable. Its action is

$$L(k)f=\left.\left(-\tfrac12\sum_{j=1}^d\partial_{x_j}^2u+Vu\right)\right|_Q.$$

The restriction depends only on $f$, since the weak derivatives on the open cell are determined by the restriction there.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../../../../Analysis/operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Sobolev class `W^{k,p}(U)`](../../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Lattice spanned by a basis matrix](../../../../../Geometry/euclidean-geometry/isometries-and-symmetry/discrete-symmetry/point-groups-and-crystal-tensors/lattice-symmetries/basis-lattice.md)
- [Dual lattice](../../../../../ComputerScience/cryptography/public-key/lattice-and-code-based-cryptography/lattice-gaussians-and-smoothing-parameter/dual-lattice.md)
- [Exponential characters are continuous](../../../../../Analysis/harmonic-analysis/fourier-series/exp-char-continuous.md)

## Proof depends on

None.

## Sources

- Victor Ivrii, *Partial Differential Equations*, University of Toronto APM346 textbook, PDF snapshot of 7 June 2021, https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf, §13.4.2, Example 13.4.8, pp. 385–386; kinetic convention (13.4.5), p. 384; Definition 4.B.3 and (4.B.12), pp. 171–172.
