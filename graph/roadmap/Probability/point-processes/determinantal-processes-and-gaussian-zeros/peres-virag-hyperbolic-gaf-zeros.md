# Peres-Virag: zeros of the hyperbolic Gaussian analytic function are determinantal

The zeros of the Gaussian power series with i.i.d. complex Gaussian coefficients form a determinantal process in the disk with the Bergman kernel.

**Theorem (Peres–Virág).** Let $(a_n)_{n\ge0}$ be i.i.d. standard complex Gaussian random variables (density $\pi^{-1}e^{-|z|^2}$ on $\mathbb C$), and let $f(z)=\sum_{n\ge0}a_nz^n$, which almost surely converges on the unit disk $\mathbb D$ and has radius of convergence exactly $1$. Then the zero set of $f$ in $\mathbb D$ is a determinantal point process with respect to Lebesgue measure with kernel

$$K(z,w)=\frac{1}{\pi(1-z\bar w)^2}\qquad(z,w\in\mathbb D).$$

Its law is invariant under the Möbius automorphisms of $\mathbb D$, and for $0<r<1$ the number of zeros in $\{|z|<r\}$ has the law of $\sum_{k\ge1}\xi_k$ with independent $\xi_k\sim\operatorname{Bernoulli}(r^{2k})$.

## Expansion


The Blaschke-product conditioning law and the covariance determinant give the conditional derivative moment in the numerator of the Kac–Rice formula (Peres–Virág, §3, Proposition 12, Corollary 13, and equations (25), (28)–(29), pp. 13–14). The disk form of Borchardt's identity converts the remaining product of a permanent and a determinant into the Bergman determinant (§3, equation (27), p. 14). State the Kac–Rice formula for this zero process and evaluate its one-point case, derive Möbius invariance from the covariance transformation, and compute the eigenvalues of the Bergman projection restricted to the radius-$r$ disk before applying the [Bernoulli count decomposition](determinantal-counts-are-bernoulli-sums.md).

## Depends on

- [Continuum determinantal point process](../determinantal-spectral-processes/continuum-determinantal-point-process.md)

## Proof depends on

- [Continuum determinantal point process](../determinantal-spectral-processes/continuum-determinantal-point-process.md)
- [Hough-Krishnapur-Peres-Virag: counts of determinantal processes are sums of independent Bernoullis](determinantal-counts-are-bernoulli-sums.md)
- [Conditional derivative moment of the disk Gaussian power series](disk-gaf-conditional-derivative-moment.md)
- [Borchardt's identity for the disk covariance matrix](borchardt-disk-covariance-identity.md)

## Sources

- Y. Peres and B. Virag, Zeros of the i.i.d. Gaussian power series: a conformally invariant determinantal process, Acta Mathematica 194 (2005), 1-35, <https://doi.org/10.1007/BF02392515>.
