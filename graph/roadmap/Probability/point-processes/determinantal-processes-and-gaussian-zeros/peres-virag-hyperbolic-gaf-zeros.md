# Peres-Virag: zeros of the hyperbolic Gaussian analytic function are determinantal

The zeros of the Gaussian power series with i.i.d. complex Gaussian coefficients form a determinantal process in the disk with the Bergman kernel.

**Theorem (Peres–Virág).** Let $(a_n)_{n\ge0}$ be i.i.d. standard complex Gaussian random variables (density $\pi^{-1}e^{-|z|^2}$ on $\mathbb C$), and let $f(z)=\sum_{n\ge0}a_nz^n$, which almost surely converges on the unit disk $\mathbb D$ and has radius of convergence exactly $1$. Then the zero set of $f$ in $\mathbb D$ is a determinantal point process with respect to Lebesgue measure with kernel

$$K(z,w)=\frac{1}{\pi(1-z\bar w)^2}\qquad(z,w\in\mathbb D).$$

Its law is invariant under the Möbius automorphisms of $\mathbb D$, and for $0<r<1$ the number of zeros in $\{|z|<r\}$ has the law of $\sum_{k\ge1}\xi_k$ with independent $\xi_k\sim\operatorname{Bernoulli}(r^{2k})$.

## Expansion

Compute the first intensity of zeros by the Edelman-Kostlan formula and verify Mobius invariance from the covariance kernel of f. Compute the joint intensities of zeros through the Kac-Rice formula for Gaussian analytic functions and identify them with determinants of the Bergman kernel via a Borchardt-type permanent-determinant identity. Deduce the law of the number of zeros in a disk from the eigenvalues r^{2k} of the restricted Bergman projection.

## Depends on

- [Continuum determinantal point process](../determinantal-spectral-processes/continuum-determinantal-point-process.md)

## Proof depends on

- [Continuum determinantal point process](../determinantal-spectral-processes/continuum-determinantal-point-process.md)
- [Hough-Krishnapur-Peres-Virag: counts of determinantal processes are sums of independent Bernoullis](determinantal-counts-are-bernoulli-sums.md)

## Sources

- Y. Peres and B. Virag, Zeros of the i.i.d. Gaussian power series: a conformally invariant determinantal process, Acta Mathematica 194 (2005), 1-35, <https://doi.org/10.1007/BF02392515>.
