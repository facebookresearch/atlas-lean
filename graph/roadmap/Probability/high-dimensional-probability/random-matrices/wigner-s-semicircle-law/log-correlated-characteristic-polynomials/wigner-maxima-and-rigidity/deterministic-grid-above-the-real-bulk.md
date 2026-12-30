# A deterministic grid above the real bulk

Let $N\ge1$ and let $\lambda_1,\ldots,\lambda_N$ be arbitrary real numbers. With $\rho_{\mathrm{sc}}(x)=\sqrt{(4-x^2)_+}/(2\pi)$, write

$$
R_N(z)=\sum_{j=1}^N\log|z-\lambda_j|-N\int_{-2}^2\log|z-x|\rho_{\mathrm{sc}}(x)\,dx
$$

for $z$ in the closed upper half-plane other than the $\lambda_j$. Fix $0<\kappa<2$ and put $a=2-\kappa$. Let $J$ consist of the $8N+1$ equally spaced points of $[-a,a]$ including both endpoints. Then

$$
\sup_{|E|<a,\ E\notin\{\lambda_1,\ldots,\lambda_N\}} R_N(E)
\le \max_{y\in J} R_N(y+i/N)+\frac98.
$$

The grid does not depend on the spectrum. For a Hermitian matrix with these eigenvalues, $R_N$ is the real part of the semicircle-centered log-characteristic polynomial.

## Depends on

- [Logarithm of the characteristic polynomial of a random matrix](../log-characteristic-polynomial-field.md)
- [Semicircle distribution defined by its density](../../semicircle-real.md)

## Proof depends on

- [Interpolating the logarithm at positive height](interpolating-the-logarithm-at-positive-height.md)
- [Semicircle density](../../semicircle-pdfreal.md)

## Sources

P. Bourgade, P. Lopatto and O. Zeitouni, *Optimal rigidity and maximum of the characteristic polynomial of Wigner matrices*, Geom. Funct. Anal. 35 (2025), 161–253, §6.1, (6.3), p. 212, for the comparison to be proved. The grid and the explicit error bound are derived here.
