# Rutherford law from the quantum Coulomb amplitude

Let $m,\hbar,k>0$, $\kappa\in\mathbb R\setminus\{0\}$, $E=\hbar^2 k^2/(2m)$ and $\eta=m\kappa/(\hbar^2 k)$. For nonrelativistic scattering by $\kappa/r$ in three dimensions, let $f(\theta)$ be the exact outgoing amplitude with logarithmic Coulomb phases. The differential cross section is the scattered rate per unit solid angle and unit incident flux. For $0<\theta<\pi$,

$$
|f(\theta)|=\frac{|\eta|}{2k\sin^2(\theta/2)},\qquad
\frac{d\sigma}{d\Omega}=|f(\theta)|^2
=\left(\frac{\kappa}{4E}\right)^2\csc^4(\theta/2).
$$

This is the classical Rutherford formula with $b=|\kappa|/E$. The squared modulus of the limiting first Born amplitude obtained from $\kappa e^{-r/a}/r$ as $a\to\infty$ has the same value. The agreement concerns the cross sections, not the complex phases.

## Depends on

- [Outgoing amplitude with logarithmic Coulomb phases](outgoing-amplitude-with-logarithmic-coulomb-phases.md)
- [Removing the screening in the first Born amplitude](removing-the-screening-in-the-first-born-amplitude.md)
- [Rutherford scattering cross section](rutherford-scattering-cross-section.md)

## Proof depends on

- [Modulus of the complex exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md)
- [Probability current and continuity equation in an electromagnetic field](../../quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/quantum-dynamics-and-matter/schrodinger-wave-mechanics/probability-current-in-an-electromagnetic-field.md): the current with zero vector potential, applied separately to the incident and outgoing branches.

## Expansion

Separate the flux calculation from the modulus identity. For the exact outgoing branch, control the remainder and its radial derivative after removing the leading logarithmically phased wave: both must be $o(r^{-1})$ at fixed angle. Justify the incident current normalization with first derivative control of the incident branch. Compute the limiting radial current of the outgoing branch per solid angle relative to the incident flux, not the current of the superposed field.

## Sources

- M. C. Li, [*Spheroidal analysis of Coulomb scattering*](https://vtechworks.lib.vt.edu/server/api/core/bitstreams/558c3697-5405-47b2-9b4b-f0aa1d4ea41a/content#page=6), *J. Math. Phys.* 15 (1974), §4, (4.7), p. 574, for the exact amplitude including its phase.
- P. Collas, [*Coulomb scattering in the Born approximation and the use of generalized functions*](https://arxiv.org/pdf/2102.13105v1), [arXiv:2102.13105v1](https://arxiv.org/abs/2102.13105), §1, p. 1, for the classical and quantum agreement; §2, (2.11)–(2.14), p. 4, for the Born limit; Appendix B, (B.12), p. 17, for the cross-section convention, not a derivative estimate for the long-range wave.
- E. Rutherford, [*The scattering of α and β particles by matter and the structure of the atom*](https://doi.org/10.1080/14786440508637080), *Philosophical Magazine* 21 (1911), §3, pp. 673–674, especially (2) and (5), for the classical angular law.
- Historical credit: W. Gordon, [*Über den Stoß zweier Punktladungen nach der Wellenmechanik*](https://doi.org/10.1007/BF01351302), *Z. Phys.* 48 (1928), pp. 180–191 (not read; unverified).
