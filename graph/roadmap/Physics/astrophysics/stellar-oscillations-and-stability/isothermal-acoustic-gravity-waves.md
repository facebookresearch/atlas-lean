# Acoustic–gravity waves in an isothermal atmosphere

Let $z$ increase upwards in a static plane-parallel atmosphere with constant downward acceleration $g>0$. Take scale height $H>0$, density $\rho(z)=\rho_0 e^{-z/H}$ with $\rho_0>0$, pressure $p=gH\rho$ and constant adiabatic exponent $\gamma>1$. Let $c$ be the adiabatic sound speed, $N$ the buoyancy frequency and $\omega_c$ the acoustic cutoff, all positive:

$$
c^2=\gamma gH,\qquad N^2=\frac{(\gamma-1)g^2}{c^2},\qquad \omega_c=\frac{c}{2H}.
$$

Neglect magnetic fields, rotation and the perturbation of the gravitational potential. Give the linear adiabatic disturbances horizontal and temporal factor $e^{i(\mathbf k\cdot x_h-\omega t)}$, where $x_h,\mathbf k\in\mathbb R^2$, $k=|\mathbf k|$ and $\omega>0$. The vertical displacement $Z$ and Eulerian pressure perturbation $P$ satisfy the system (prime denotes $d/dz$)

$$
Z'=\frac{g}{c^2}Z+\frac{1}{\rho c^2}\left(\frac{c^2k^2}{\omega^2}-1\right)P,
\qquad P'=\rho(\omega^2-N^2)Z-\frac{g}{c^2}P.
$$

**Theorem.** For $m\in\mathbb C$, the system admits a solution

$$
Z(z)=A e^{z/(2H)}e^{imz},\qquad P(z)=D e^{-z/(2H)}e^{imz},
\qquad (A,D)\in\mathbb C^2\setminus\{(0,0)\},
$$

if and only if

$$
m^2=\frac{\omega^2-\omega_c^2}{c^2}-k^2\left(1-\frac{N^2}{\omega^2}\right).
$$

Vertical propagation corresponds to $m^2>0$: the acoustic branch has $\omega>\omega_c$ and the internal gravity branch has $0<\omega<N$. For $m^2<0$ the wave is vertically evanescent, with the exponential stratification factors removed. At $m=0$ there is no vertical phase variation.

## Depends on

- [Lagrangian displacement](lagrangian-displacement.md) — the distinction between the displacement and an Eulerian pressure perturbation.
- [Speed of sound in an ideal gas](../../waves-and-acoustics/sound-in-gases/speed-of-sound-in-an-ideal-gas.md) — the adiabatic sound-speed convention.
- [Complex exponential in real coordinates](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-in-real-coordinates.md) — phase and amplitude factors.
- [Derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md) — the height derivatives.

## Proof depends on

- [Complex exponential derivative](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md) — derivatives of the vertical factors.
- [Addition law for the complex exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/addition-law-for-the-complex-exponential.md) — multiplication of exponential factors.
- [Leibniz formula for the determinant](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md) — the two-by-two amplitude determinant.

## Sources

- [G. I. Ogilvie, *Astrophysical fluid dynamics*, J. Plasma Phys. 82 (2016), 205820301, accepted manuscript, §11.4 (11.39)–(11.41), (11.47)–(11.53) and Example A.23 (A 46)–(A 48), p. 88][ogilvie2016afd] — the equilibrium, displacement equations and vertical wave convention.
- [G. Jovanovic, *Acoustic–gravity waves and their role in the ionospheric D region–lower thermosphere interaction*, Ann. Geophys. 42 (2024), 491–500, §2, (7)–(8), (10)–(12) and Fig. 1, pp. 492–493][jovanovic2024acoustic] — the exact dispersion relation and propagation regions.

[ogilvie2016afd]: https://arxiv.org/abs/1604.03835v1
[jovanovic2024acoustic]: https://angeo.copernicus.org/articles/42/491/2024/angeo-42-491-2024.pdf
