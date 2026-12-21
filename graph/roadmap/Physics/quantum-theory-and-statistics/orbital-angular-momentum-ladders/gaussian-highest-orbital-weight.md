# Gaussian highest orbital weight

Let $\psi_{0,0}(x)=\pi^{-3/4}e^{-|x|^2/2}$. For every integer $\ell\ge0$ the wave function

$$\psi_{\ell,\ell}(x)=\frac{(x_1+i x_2)^\ell}{\sqrt{\ell!}}\,\psi_{0,0}(x)$$

has norm one and belongs to $\mathcal H_{\ell,\ell}$. In particular it has third component $+\ell$ and is annihilated by $L_+$.

## Depends on

- [Orbital weights on polynomial Gaussians](orbital-weights-on-polynomial-gaussians.md)

## Proof depends on

- [Shifts and norms on a joint orbital weight](shifts-and-norms-on-a-joint-orbital-weight.md)
- [Gaussian integral](../../../Analysis/real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md)
- [Segal–Bargmann–Fock space](../../../Analysis/harmonic-analysis/time-frequency-representations/segal-bargmann-fock-space.md): its one-variable normalized monomial, rescaled by $x_1+i x_2=\sqrt{\pi}\,w$, gives the planar Gaussian squared norm $\ell!$ of $(x_1+i x_2)^\ell$ with measure $\pi^{-1}e^{-(x_1^2+x_2^2)}\,dx_1\,dx_2$.

## Expansion

Attach the $x_+=x_1+ix_2$ commutators in (8.31) and their use to raise the joint highest weight from (8.30) to (8.32), p. 212.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=224), AMS Graduate Studies in Mathematics 157, §8.2, p. 212, (8.30), the $x_+$ identities in (8.31), the positive-weight choice in (8.32), and the normalization statement after (8.33).
