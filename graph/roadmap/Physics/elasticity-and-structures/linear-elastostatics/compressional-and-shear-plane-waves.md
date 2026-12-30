# Compressional and shear plane waves with a non-affine profile

Consider a homogeneous isotropic linear elastic solid filling $\mathbb R^3$, with constant density $\rho>0$, real Lamé constants $\lambda,\mu$ satisfying $\mu>0$ and $3\lambda+2\mu>0$, and no body force. Write $c_P=\sqrt{(\lambda+2\mu)/\rho}$ and $c_S=\sqrt{\mu/\rho}$ for the P and S speeds.

Fix a unit propagation direction $k\in\mathbb R^3$, a nonzero polarisation vector $a\in\mathbb R^3$ and a speed $c>0$. Let $f:\mathbb R\to\mathbb R$ be twice continuously differentiable with $f''(s)\ne 0$ for at least one $s\in\mathbb R$. The displacement

$$
u(x,t)=a\,f(k\cdot x-ct),\qquad (x,t)\in\mathbb R^3\times\mathbb R,
$$

satisfies the [Navier–Cauchy equation](navier-cauchy-equation-of-isotropic-elastodynamics.md) pointwise if and only if one of the following holds:

- **Compressional (P):** $a$ is parallel to $k$ and $c=c_P$.
- **Shear (S):** $a\cdot k=0$ and $c=c_S$.

## Depends on

- [Navier–Cauchy equation of linear isotropic elastodynamics](navier-cauchy-equation-of-isotropic-elastodynamics.md)

## Proof depends on

- [Chain rule for derivatives of functions of one variable over normed fields](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [Squared P-wave speed](../../../EarthScience/solid-earth-geophysics/p-and-s-wave-speeds/elastic-p-wave-speed-sq.md)
- [Squared S-wave speed](../../../EarthScience/solid-earth-geophysics/p-and-s-wave-speeds/elastic-s-wave-speed-sq.md)
- [P waves are faster than S waves](../../../EarthScience/solid-earth-geophysics/p-and-s-wave-speeds/elastic-p-faster-than-s.md)

## Related result

For the classification of plane waves with harmonic profiles, see [Helmholtz decomposition into P and S waves](helmholtz-p-and-s-wave-decomposition-in-elastodynamics.md).

## Sources

- A. E. H. Love, [*A Treatise on the Mathematical Theory of Elasticity*](https://archive.org/details/cu31924001072259), 3rd ed., Cambridge University Press (1920), Art. 69, (19), p. 100, and Art. 70(b), p. 102, for the positive bulk and shear moduli; Art. 204, (1), p. 297, (4)–(6) and the travelling profiles on p. 298, and (7) with the component equations just above it on p. 299. Here $k$ collects Love's direction cosines. The alternatives express the component equations along and perpendicular to $k$ for a single profile with fixed polarisation. The hypothesis on $f''$ makes the nonzero second-derivative vector needed in the elimination explicit at one phase. Art. 207, (15)–(16), pp. 301–302, concerns discontinuity fronts rather than these smooth plane waves.
