# Cardy's conformal crossing formula in Carleson's coordinates

Cardy's conformal crossing functional $\mathcal{C}(D; a, b, c, d)$ is defined via the conformal map $\Phi$ of a Jordan quad onto the unit-side equilateral triangle $T$ sending $(a, b, c)$ to $(A, B, C)$.

Let $D \subset \mathbb{C}$ be a bounded Jordan domain with four distinct boundary points $a, b, c, d \in \partial D$ ordered counterclockwise. Let $T \subset \mathbb{C}$ be the equilateral triangle with vertices $A = 0$, $B = 1$, and $C = e^{i\pi/3}$, and let $\Phi : \overline{D} \to \overline{T}$ be the unique conformal homeomorphism (by the Riemann mapping and Carathéodory theorems) satisfying $\Phi(a) = A$, $\Phi(b) = B$, and $\Phi(c) = C$. Then $\Phi(d)$ lies on the segment $[C, A]$, and **Cardy's formula** (in Carleson's triangular form) defines the conformally invariant crossing functional

$$
\mathcal{C}(D; a, b, c, d) := |\Phi(d) - C| \in (0, 1),
$$

equivalently expressed on the upper half-plane by sending $(a, b, c, d)$ to $(0, \eta, 1, \infty)$ with cross-ratio $\eta \in (0, 1)$ as

$$
\mathcal{C}(D; a, b, c, d) = \frac{\Gamma(2/3)}{\Gamma(1/3)^2} \int_0^\eta \bigl(u(1 - u)\bigr)^{-2/3}\, du.
$$

## Expansion

Statement prerequisites:

- [Riemann mapping theorem](../../../Analysis/complex-analysis/geometric-function-theory/riemann-mapping-theorem/riemann-mapping-normalized.md)

Proof prerequisites:

- [Riemann mapping theorem](../../../Analysis/complex-analysis/geometric-function-theory/riemann-mapping-theorem/riemann-mapping-normalized.md)

## Sources

- J. L. Cardy, *Critical percolation in finite geometries*, J. Phys. A 25 (1992), L201–L206, [IOP](https://doi.org/10.1088/0305-4470/25/4/009).
- W. Werner, *Lectures on two-dimensional critical percolation*, IAS/Park City Math. Ser. 16, AMS (2009), Section 2, [AMS](https://doi.org/10.1090/pcms/016).
