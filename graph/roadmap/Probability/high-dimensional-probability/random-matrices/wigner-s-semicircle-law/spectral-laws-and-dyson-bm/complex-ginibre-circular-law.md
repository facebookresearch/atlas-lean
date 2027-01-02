# Circular law for complex Gaussian matrices

Let $(g_{ij})_{i,j\ge 1}$ be independent complex random variables with common density $\pi^{-1}e^{-|w|^2}$ with respect to planar Lebesgue measure $d^2w$ on $\mathbb C$. For each integer $n\ge 1$, put $G_n=n^{-1/2}(g_{ij})_{1\le i,j\le n}$. With probability one, the empirical spectral distributions $\mu_{G_n}$ converge weakly to the probability measure with density $\pi^{-1}\mathbf 1_{\{|w|\le 1\}}$ with respect to $d^2w$. Weak convergence means convergence on every bounded continuous real test function, on the same probability-one event.

## Depends on

- [Empirical spectral distribution of a complex matrix](complex-matrix-empirical-spectral-distribution.md)

## Proof depends on

- The Ginibre joint eigenvalue density for the normalized ensemble, equation (2) in the source below. The one- and two-point identities used here follow by expanding its Vandermonde determinant in orthonormal monomials.

## Proof outline

For $z,w\in\mathbb C$, the density in equation (2) gives the projection kernel

$$
  K_n(z,w)=\sum_{k=0}^{n-1}\phi_k(z)\overline{\phi_k(w)},\qquad
  \phi_k(z)=\left(\frac{n^{k+1}}{\pi k!}\right)^{1/2}z^k e^{-n|z|^2/2}\quad(k\ge 0).
$$

The functions $\phi_k$ are orthonormal for planar Lebesgue measure. Integrating the joint density shows that the expected empirical measure has density

$$
  \frac{K_n(z,z)}{n}=\frac{1}{\pi}e^{-n|z|^2}\sum_{k=0}^{n-1}\frac{(n|z|^2)^k}{k!}.
$$

The sum with its exponential factor is the probability that a Poisson variable of mean $n|z|^2$ is at most $n-1$. It tends to one for $|z|<1$ and zero for $|z|>1$. The density is bounded by $1/\pi$, so integration against compactly supported continuous functions gives convergence of expected integrals.

For a compactly supported real Lipschitz function $f$ with Lipschitz constant $L$, the one- and two-point identities give

$$
  \operatorname{Var}\left(\int f\,d\mu_{G_n}\right)
  =\frac{1}{2n^2}\iint_{\mathbb C^2}|f(z)-f(w)|^2 |K_n(z,w)|^2\,d^2z\,d^2w.
$$

The integral with $|z-w|^2$ in place of $|f(z)-f(w)|^2$ equals $2$: expand $|z-w|^2$ and use orthonormality together with $z\phi_k(z)=\sqrt{(k+1)/n}\,\phi_{k+1}(z)$. The variance is therefore at most $L^2/n^2$. Chebyshev's inequality and Borel–Cantelli give almost-sure convergence on each such test, without any independence assumption across matrix sizes. Taking a countable uniformly dense family of compactly supported Lipschitz tests gives vague convergence on one probability-one event. Since the limit is a probability measure, this upgrades to weak convergence.

## Sources

- Terence Tao and Van Vu, with an appendix by Manjunath Krishnapur, *Random matrices: Universality of ESDs and the circular law*, Ann. Probab. 38 (2010), 2023–2065 ([published article](https://doi.org/10.1214/10-AOP534); [arXiv manuscript](https://arxiv.org/pdf/0807.4898)). Equation (2), p. 4, records the Ginibre density and credits Mehta's verification of the Gaussian limit; §1.12, p. 6, uses that limit as the reference case.

## Remarks

Section, equation, and page numbers above refer to the arXiv preprint of the published article.
