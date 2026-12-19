# Johnson–Nyquist emission and classical band noise

Let a linear two-terminal resistor have a constant real resistance $R>0$ on the frequency band of interest. Assume thermal equilibrium at a single absolute temperature $T>0$ shared by all elements exchanging energy with it, with linear, reciprocal, lossless interconnections. Let $k_B>0$ and $h>0$ be the Boltzmann and Planck constants.

Write $\varepsilon_T(f)$ for the Planck oscillator energy above the ground state. The one-sided open-circuit **thermal emission** density at ordinary frequency $f>0$ is

$$
S_{\mathrm{em}}(f)=4R\,\varepsilon_T(f)=4R\,\frac{hf}{e^{hf/(k_BT)}-1}.
$$

It excludes zero-point fluctuations. At fixed $R,T$ the low-frequency limit is $4k_BTR$ when the model extends down to zero. At given $R,T$ neither the material nor the carrier species enters the result separately.

In the classical model the stationary, zero-mean open-circuit voltage noise has one-sided density $S_{\mathrm{cl}}(f)=4k_BTR$. Its mean-square voltage after ideal filtering to a finite band $[a,b]$, $0\le a\le b$, is

$$
\langle V_{[a,b]}^2\rangle=\int_a^b S_{\mathrm{cl}}(f)\,df=4k_BTR(b-a).
$$

This white spectrum approximates the thermal emission spectrum for $hf\ll k_BT$ throughout the band. The band identity is exact in the classical model, not at arbitrary nonzero frequencies in the quantum model.

## Depends on

- [One-sided voltage noise conventions](one-sided-voltage-noise-conventions.md)
- [Planck Oscillator Energy](../../../Chemistry/chemical-thermodynamics/quantum-statistics-and-fluctuations/planck-oscillator-energy.md)
- [Planck's constant h = 2πħ](../../quantum-mechanics/particle-in-a-box-and-one-dimensional-models/planck-h.md)
- [Thermal power in each direction of a matched line](thermal-power-in-each-direction-of-a-matched-line.md)
- [Power from a noise source into a matched load](power-from-a-noise-source-into-a-matched-load.md)

## Proof depends on

- [The complex exponential is holomorphic and equal to its own derivative](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)

## Sources

- J. F. Qu et al., [*Johnson noise thermometry*](https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=926958), *Meas. Sci. Technol.* 30 (2019), 112001, NIST manuscript, pp. 1–2, (1)–(2) and the paragraphs following them, for the thermal spectrum, zero-point convention, white limit and independence of material at fixed resistance.
- A. A. Clerk et al., [*Introduction to quantum noise, measurement, and amplification*](https://arxiv.org/pdf/0810.4729v2#page=70), *Rev. Mod. Phys.* 82 (2010), 1155–1208, arXiv:0810.4729v2, Appendix D.3, (D35)–(D39) and footnote 25, for the open port and the one-sided normalization.
- N. E. Flowers-Jacobs et al., [*The NIST Johnson Noise Thermometry System for the Determination of the Boltzmann Constant*](https://nvlpubs.nist.gov/nistpubs/jres/122/jres.122.046.pdf#page=2), *J. Res. NIST* 122 (2017), article 46, p. 2, (1) and the following paragraph, for the classical band approximation.
- MIT Department of Physics, [*Johnson Noise and Shot Noise*](https://ocw.mit.edu/courses/8-13-14-experimental-physics-i-ii-junior-lab-fall-2016-spring-2017/26a060b7d4f0e546a3f9648bababf994_MIT8_13-14F16-S17exp43.pdf#page=4), Junior Lab, revision 1.65 (3 September 2013), MIT OpenCourseWare 8.13–8.14, Fall 2016–Spring 2017, §II.1, p. 4, (6) and (9), for the differential variance and mean excitation energy.
- H. Nyquist, [*Thermal Agitation of Electric Charge in Conductors*](https://doi.org/10.1103/PhysRev.32.110), *Phys. Rev.* 32 (1928), pp. 110–113 (not read; unverified).
- J. B. Johnson, [*Thermal Agitation of Electricity in Conductors*](https://doi.org/10.1103/PhysRev.32.97), *Phys. Rev.* 32 (1928), pp. 97–109 (not read; unverified).
