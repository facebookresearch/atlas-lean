# Mie cross sections and the Rayleigh limit

Consider the homogeneous nonmagnetic sphere in vacuum with radius $a>0$, incident wavenumber $k>0$, $x=ka$, nonzero relative index $m$ and $\operatorname{Im}m\ge0$. For the plane-wave solution with electric and magnetic coefficients $a_n,b_n$, the target is convergence of the flux formulas for extinction and scattering cross sections (power removed from the incident wave and radiated power, respectively, divided by incident intensity):

$$
\begin{aligned}
\sigma_{\rm ext}&=\frac{2\pi}{k^2}\sum_{n=1}^\infty(2n+1)\operatorname{Re}(a_n+b_n),\\
\sigma_{\rm sca}&=\frac{2\pi}{k^2}\sum_{n=1}^\infty(2n+1)(|a_n|^2+|b_n|^2).
\end{aligned}
$$

For $x\to0^+$ at fixed $m$ with $nm^2+n+1\ne0$ for every positive integer $n$, the dipole and higher electric orders to control are

$$
a_1=-\frac{2i}{3}\frac{m^2-1}{m^2+2}x^3+O(x^5),\quad b_1=O(x^5),\quad a_n=O(x^{2n+1})\quad(n\ge2\text{ fixed}).
$$

The desired leading scattering cross section is $\sigma_{\rm Ray}=(8\pi/3)k^4 a^6|(m^2-1)/(m^2+2)|^2$. The index-matched case $m^2=1$ needs a zero-contrast statement, not a ratio to this expression. Here $i^2=-1$.

## Depends on

- [Maxwell fields for a homogeneous sphere](maxwell-fields-for-a-homogeneous-sphere.md): existence and material domain of the field used in the fluxes.
- [Mie coefficients from nonsingular matching](mie-coefficients-from-nonsingular-matching.md): normalization of $a_n,b_n$.
- [Poynting's theorem](../electrodynamics/poynting-theorem.md): the power flux convention.
- [Transversality, field magnitudes and energy flux of a vacuum plane wave](../electromagnetic-radiation-foundations/vacuum-plane-waves-are-transverse-with-e-equal-to-c-b.md): incident intensity.
- [Convergence of a series in order](../../../Analysis/sequences-and-series/convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum.md): convergence by increasing degree.
- [Rayleigh scattering cross section of a small dielectric sphere](rayleigh-scattering-by-a-small-dielectric-sphere.md): the comparison value at $\varepsilon_r=m^2$.

## Proof depends on

- [Angular orthogonality in the Mie expansion](angular-orthogonality-in-the-mie-expansion.md): angular integration of the radiated power.
- [Optical theorem for time-harmonic wave scattering](optical-theorem-for-wave-scattering.md): the polarized forward amplitude for extinction.

## Expansion

Derive the two series from far-field fluxes and justify the limit and sum interchanges. Separate fixed-degree Taylor estimates from a bound summable over the electric and magnetic tails that suffices for the Rayleigh limit. Specify the domain of validity around resonances. Treat whispering-gallery resonances and the large-size extinction question separately: determine what additional contrast and limiting hypotheses are needed for $\sigma_{\rm ext}\to2\pi a^2$ as $ka\to\infty$ at fixed $a$.

## Sources

- A. Lakhtakia and T. G. Mackay, [*Electromagnetic scattering by homogeneous, isotropic, dielectric-magnetic sphere with topologically insulating surface states*](https://arxiv.org/pdf/2003.12963v1), JOSA B 33 (2016), 603–609, arXiv:2003.12963v1, §2.10, pp. 7–8, (38)–(40) and (45)–(46), for the efficiency series, with zero surface admittance and unit relative permeability. The cross sections use the area $\pi a^2$.
- D. C. Tzarouchis, P. Ylä-Oijala and A. Sihvola, [*Unveiling the scattering behavior of small spheres*](https://arxiv.org/pdf/1606.05523v4), Physical Review B 94 (2016), 140301, arXiv:1606.05523v4, p. 1, (3)–(4), for the dipole terms only, not a uniform estimate of the multipole tail.
- M. Born and E. Wolf, [*Principles of Optics*](https://doi.org/10.1017/CBO9781139644181), 7th ed., Cambridge University Press (1999), §14.5 (not read; unverified).
