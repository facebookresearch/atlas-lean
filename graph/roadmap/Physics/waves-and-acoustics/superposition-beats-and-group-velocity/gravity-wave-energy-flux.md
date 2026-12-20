# Energy flux at group velocity for surface gravity waves

Consider the linear theory of irrotational waves about rest in a homogeneous, incompressible, inviscid liquid of density $\rho>0$. Let $x\in\mathbb R$ be horizontal position, $y$ height and $t\in\mathbb R$ time. The liquid occupies $-h<y<0$ for a constant depth $h>0$. Gravity $g>0$ acts downwards; assume uniform external pressure and no surface tension. For surface elevation $\eta$ and velocity $-\nabla\phi$ in $(x,y)$ the boundary conditions read

$$
\phi_y=0\quad(y=-h),\qquad \eta_t=-\phi_y,\quad \phi_t=g\eta\quad(y=0).
$$

For amplitude $a>0$ and wavenumber $k>0$, take the rightward mode with angular frequency $\omega=\omega(k)=\sqrt{gk\tanh(kh)}$, phase speed $c=\omega/k$ and phase $\psi=kx-\omega t$. Its elevation $\eta$ and potential $\phi$ are

$$
\eta=a\sin\psi,\qquad
\phi=\frac{ga}{\omega}\frac{\cosh(k(y+h))}{\cosh(kh)}\cos\psi.
$$

Use the pressure perturbation $p'=\rho\phi_t$. At fixed $x$, let $\langle\cdot\rangle$ denote the time average from $0$ to $2\pi/\omega$. Write $E$ for mean wave energy per horizontal area and $F$ for mean pressure work per time and unit crest length:

$$
E=\left\langle\frac{\rho g}{2}\eta^2+\frac{\rho}{2}\int_{-h}^0 |\nabla\phi|^2\,dy\right\rangle,
\qquad F=\left\langle\int_{-h}^0 p'(-\phi_x)\,dy\right\rangle.
$$

Then the group velocity converts stored energy to flux:

$$
E=\frac{\rho ga^2}{2},\qquad F=E\,\omega'(k)=E\,\frac{c}{2}\left(1+\frac{2kh}{\sinh(2kh)}\right).
$$

## Depends on

- [Group velocity of a narrow-band wave packet](group-velocity-of-a-wave-packet.md)
- [Mean over one period](../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/period-mean.md)
- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Remarks

The source's claims beyond the statement above. Lamb compares this energy speed with the speed of [beats of two harmonic waves](beats-of-two-harmonic-waves.md) of nearby wavenumbers (Arts. 236–237, (1)–(5) and the paragraph after (12), pp. 381, 383). He gives the shallow-water limit $F/(Ec)\to 1$ as $kh\to 0$ and computes $F=Ec/2$ for infinite depth (Art. 236, after (5), p. 381; Art. 237, (8)–(10), p. 383).

## Related topics

- [Dispersion relation from the linearized free-surface conditions](../../../EarthScience/geophysical-fluid-dynamics/dispersion-of-surface-gravity-waves/dispersion-from-surface-conditions.md)

## Sources

- H. Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb), 6th ed. (1932), Dover printing (1945), Arts. 227–228, (1)–(6) of Art. 227 and (4)–(5) of Art. 228, pp. 363–364 (boundary conditions); Art. 229, (11)–(12), p. 369 (mode); Art. 230, pp. 369–370, especially the paragraph after (2) on travelling waves (energy); Art. 236, (1)–(5), p. 381, and Art. 237, (8)–(12), p. 383 (group velocity and pressure work). Here $\omega$ is Lamb's $\sigma$.
- Lord Rayleigh, [*The Theory of Sound*](https://archive.org/details/theorysound07raylgoog), vol. I, 2nd ed., Macmillan (1894), Appendix, (1), p. 475, and the flux ratio preceding (4), then (4)–(8), p. 477. Rayleigh takes depth positive downwards, uses a cosine elevation and averages energy over a long stretch, neglecting the incomplete wavelength at the end. Here the time mean spans exactly one period; for this travelling mode it equals the spatial mean over any positive integer number of wavelengths.
