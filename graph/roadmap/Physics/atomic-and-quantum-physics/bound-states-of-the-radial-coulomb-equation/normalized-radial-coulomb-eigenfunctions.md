# Normalized Coulomb radial eigenfunctions

Fix $\gamma>0$ and integers $0\le\ell\le n$. At energy $E_n=-(\gamma/(2(n+1)))^2$, set $z=\gamma r/(n+1)$. A normalized radial factor is

$$
R_{n,\ell}(r)=\sqrt{\frac{\gamma^3(n-\ell)!}{2(n+1)^4(n+\ell+1)!}}\; z^\ell e^{-z/2}L_{n-\ell}^{(2\ell+1)}(z).
$$

The normalization means $\int_0^\infty |R_{n,\ell}(r)|^2r^2\,dr=1$. The corresponding eigenfunction of $A_\ell$ in the unweighted space is $u_{n,\ell}(r)=rR_{n,\ell}(r)$.

## Depends on

- [Reduced radial Coulomb operator](reduced-radial-coulomb-operator.md)
- [Laguerre polynomial factor for a Coulomb radial state](laguerre-factor-for-coulomb-states.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Termination and square integrability at infinity](termination-and-square-integrability-at-infinity.md)
- [Radial Coulomb eigenvalues at fixed orbital index](eigenvalues-at-fixed-orbital-index.md)
- [Generalized Laguerre square integral with shifted weight](generalized-laguerre-square-integral-with-shifted-weight.md)

## Expansion


The shifted-weight Laguerre integral (10.68), with $j=n-\ell$ and $k=2\ell+1$, supplies the unit norm after the radial rescaling $z=\gamma r/(n+1)$ in (10.66). The remaining proof steps are to connect termination and square integrability at infinity to the eigenvalue at fixed orbital index.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=280), 2nd ed., AMS Graduate Studies in Mathematics 157, §10.4: Theorem 10.10, (10.65)–(10.66), p. 268, gives the normalized radial factor. The Laguerre integral (10.68) is stated and used on p. 269; its proof is posed as an exercise in Problem 10.11, p. 271. For the unitary identification $u(r)=rR(r)$ see (10.49), p. 266, and (10.77), p. 270.

## Related topics

- [Hydrogen 1s radial function](../../../Chemistry/quantum-chemistry-and-spectroscopy/angular-momentum-rigid-rotor-and-hydrogen-like-a/hydrogen-radial10.md)
- [Hydrogen 2s radial function](../../../Chemistry/quantum-chemistry-and-spectroscopy/angular-momentum-rigid-rotor-and-hydrogen-like-a/hydrogen-radial20.md)
- [Hydrogen 2p radial function](../../../Chemistry/quantum-chemistry-and-spectroscopy/angular-momentum-rigid-rotor-and-hydrogen-like-a/hydrogen-radial21.md)
