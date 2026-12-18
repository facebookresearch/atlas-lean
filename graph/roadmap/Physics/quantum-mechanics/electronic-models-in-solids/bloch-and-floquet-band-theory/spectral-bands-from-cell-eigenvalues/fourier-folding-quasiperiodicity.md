# Bloch translation law for shifted Fourier series

Let $d\ge1$ be an integer, let $\Gamma$ be the integer span of a basis of $\mathbb R^d$, and let $\Gamma^*=\{p\in\mathbb R^d:p\cdot a\in2\pi\mathbb Z\text{ for every }a\in\Gamma\}$. Fix $k\in\mathbb R^d$ and a family of complex coefficients $(c_p)_{p\in\Gamma^*}$ with $\sum_{p\in\Gamma^*}|c_p|<\infty$. Define

$$U(x)=\sum_{p\in\Gamma^*}c_p e^{i(k+p)\cdot x},\qquad x\in\mathbb R^d.$$

Then $U(x+a)=e^{ik\cdot a}U(x)$ for every $x\in\mathbb R^d$ and $a\in\Gamma$.

## Depends on

- [Lattice spanned by a basis matrix](../../../../../Geometry/euclidean-geometry/isometries-and-symmetry/discrete-symmetry/point-groups-and-crystal-tensors/lattice-symmetries/basis-lattice.md)
- [Dual lattice](../../../../../ComputerScience/cryptography/public-key/lattice-and-code-based-cryptography/lattice-gaussians-and-smoothing-parameter/dual-lattice.md)
- [Exponential characters are continuous](../../../../../Analysis/harmonic-analysis/fourier-series/exp-char-continuous.md)

## Proof depends on

None.

## Sources

- Victor Ivrii, *Partial Differential Equations*, University of Toronto APM346 textbook, PDF snapshot of 7 June 2021, https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf, §13.4.3, Band spectrum, p. 388; Definition 4.B.3, p. 171.
