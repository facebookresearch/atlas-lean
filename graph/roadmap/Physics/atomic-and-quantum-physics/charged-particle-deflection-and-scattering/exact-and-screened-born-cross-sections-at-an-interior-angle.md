# Exact and screened Born cross sections at an interior angle

Let $m,\hbar,k>0$, $\kappa\in\mathbb R\setminus\{0\}$,
$E=\hbar^2k^2/(2m)$ and $\eta=m\kappa/(\hbar^2k)$. For three-dimensional
nonrelativistic scattering by $\kappa/r$, let $f(\theta)$ be the outgoing
amplitude with logarithmic Coulomb phases for unit incident amplitude.
Let $f_{B,a}(\theta)$ be the first Born amplitude for the screened potential
$\kappa e^{-r/a}/r$, with screening length $a>0$.

Fix $0\lt\theta\lt\pi$. The differential cross section is the outgoing rate
per unit solid angle divided by the incident flux. Use the
[separated currents](radial-current-of-the-separated-coulomb-branch.md) with
the incident direction along the positive $z$ axis. Then

$$
|f(\theta)|=\frac{|\eta|}{2k\sin^2(\theta/2)},\qquad
\frac{d\sigma}{d\Omega}
=\frac{\lim_{r\to\infty}r^2J_r(\psi_{\rm out})}
       {\lim_{r\to\infty}J_z(\psi_{\rm in})}=|f(\theta)|^2.
$$

For either sign of the coupling,

$$
|f(\theta)|^2=\left|\lim_{a\to\infty}f_{B,a}(\theta)\right|^2
=\left(\frac{\kappa}{4E}\right)^2\csc^4(\theta/2).
$$

This is the classical Rutherford law with $b=|\kappa|/E$. The agreement is
between cross sections, not complex amplitudes. No finite value at the
forward angle is asserted.

## Depends on

- [Outgoing amplitude with logarithmic Coulomb phases](outgoing-amplitude-with-logarithmic-coulomb-phases.md)
- [First Born amplitude with exponential screening](first-born-amplitude-with-exponential-screening.md)
- [Rutherford scattering cross section](rutherford-scattering-cross-section.md)
- [Radial current of the separated Coulomb branch](radial-current-of-the-separated-coulomb-branch.md)

## Proof depends on

- [Removing the screening in the first Born amplitude](removing-the-screening-in-the-first-born-amplitude.md)
- [Modulus of the complex exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md)

## Expansion

Compare the current ratio with the modulus of the exact amplitude. Take the
screening limit only after evaluating the screened Born integral.

## Sources

- P. Collas, [*Coulomb scattering in the Born approximation and the use of generalized functions*](https://arxiv.org/pdf/2102.13105v1), [arXiv:2102.13105v1](https://arxiv.org/abs/2102.13105) (2021), §1, p. 1 (not read; unverified), for the classical and quantum agreement, §2, (2.11)–(2.14), p. 4 (not read; unverified), for the Born limit, and Appendix B, (B.12), p. 17 (not read; unverified), for the cross-section convention, not a derivative estimate for the long-range wave.
- E. Rutherford, [*The scattering of α and β particles by matter and the structure of the atom*](https://doi.org/10.1080/14786440508637080), *Philosophical Magazine* 21 (1911), §3, pp. 673–674, especially (2) and (5) (not read; unverified), for the classical angular law.
- Historical credit: W. Gordon, [*Über den Stoß zweier Punktladungen nach der Wellenmechanik*](https://doi.org/10.1007/BF01351302), *Z. Phys.* 48 (1928), pp. 180–191 (not read; unverified).

The comparison of the separated current with both cross sections is derived here.
