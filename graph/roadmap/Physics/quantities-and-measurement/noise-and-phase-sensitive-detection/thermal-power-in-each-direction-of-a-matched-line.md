# Thermal power in each direction of a matched line

A uniform, lossless, reciprocal, nondispersive line supports one transverse electromagnetic mode with speed $v>0$ and characteristic impedance $R>0$. Two linear resistors of resistance $R$ terminate it, one at each end. The system is in thermal equilibrium at a common absolute temperature $T>0$.

Use the continuum spectrum in ordinary frequency $f>0$, not the discrete resonances of a finite shorted line. Write $u_T(f)$ for mean thermal energy per unit length per hertz and $P_+(f),P_-(f)$ for the nonnegative power densities in the two directions. With $\varepsilon_T(f)$ the Planck mean energy per standing mode above the ground state, $hf/(e^{hf/(k_BT)}-1)$ for Planck and Boltzmann constants $h,k_B>0$,

$$
u_T(f)=\frac{2}{v}\varepsilon_T(f),\qquad
P_+(f)=P_-(f)=\frac{v}{2}u_T(f)=\varepsilon_T(f).
$$

In any finite band $[a,b]$ with $0<a<b$ in this range, each termination emits and absorbs the same power $\int_a^b\varepsilon_T(f)\,df$. This is power in one direction, not net heat transfer. In the classical model the mode energy is instead $k_BT$, half electric and half magnetic.

## Depends on

- [Wave speed of a lossless line](../../electromagnetism-and-circuits/circuit-theory/transmission-line-waves-termination-and-reflecti/wave-speed.md)
- [Characteristic impedance of a lossless line](../../electromagnetism-and-circuits/circuit-theory/transmission-line-waves-termination-and-reflecti/characteristic-impedance.md)
- [Planck Oscillator Energy](../../../Chemistry/chemical-thermodynamics/quantum-statistics-and-fluctuations/planck-oscillator-energy.md)

## Proof depends on

- [Standing modes of a shorted transmission line](standing-modes-of-a-shorted-transmission-line.md)
- [A traveling wave carries power at the wave speed times its energy](../../electromagnetism-and-circuits/circuit-theory/telegrapher-s-equations-and-line-energy/traveling-wave-power-flux-eq-speed-mul-e.md): the classical flux magnitude for a single travelling wave, reversing the coordinate for the other direction.
- [A matched load reflects nothing](../../electromagnetism-and-circuits/circuit-theory/transmission-line-waves-termination-and-reflecti/matched-load-reflection-eq-zero.md)
- [Bose–Einstein occupation of independent modes](../../../StatisticalMechanics/quantum-statistical-mechanics/quantum-gases-and-condensation/bose-einstein-occupation-of-independent-modes.md)
- [Equipartition for a quadratic degree of freedom](../../thermodynamics-and-heat-transfer/kinetic-theory-fluctuations-and-transport/equipartition-for-a-quadratic-degree-of-freedom.md)

## Expansion

Pass from the shorted resonator count to the continuum thermal energy per unit length in a fixed band. Justify using that density in the equilibrium matched line. Resolve the field into opposite travelling modes and show that their energy densities add and are equal by equilibrium symmetry. Zero net power alone does not fix their magnitude.

Extend the single-wave flux relation to the band average. In the thermal quantum model, justify the directional mode normalization and the occupation-weighted energy flux above vacuum before passing to the spectral density. Identify each outgoing wave with emission from its matched termination using full absorption of incoming waves.

## Sources

- D. Staelin, [*Receivers, Antennas, and Signals*, Ch. 2, Detection](https://ocw.mit.edu/courses/6-661-receivers-antennas-and-signals-spring-2003/1c0d07428cff75eda2f1599e8368fd53_ch2new.pdf#page=2), MIT OpenCourseWare 6.661, Spring 2003, §2.1.1, pp. 10–14, Figs. 2.1-1–2.1-2 and (2.1.1), (2.1.4)–(2.1.17) and p. 18, (2.1.29), for the matched port, mode density, split into two directions, group speed and classical band power.
- A. A. Clerk et al., [*Introduction to quantum noise, measurement, and amplification*](https://arxiv.org/pdf/0810.4729v2#page=64), *Rev. Mod. Phys.* 82 (2010), 1155–1208, arXiv:0810.4729v2, Appendix C.3, (C41)–(C43) and the equilibrium argument following (C43), (C55)–(C58), and D.1, (D4)–(D12), pp. 67–68, for absorption at a match, the two travelling fields, thermal occupation and band balance.
- MIT Department of Physics, [*Johnson Noise and Shot Noise*](https://ocw.mit.edu/courses/8-13-14-experimental-physics-i-ii-junior-lab-fall-2016-spring-2017/26a060b7d4f0e546a3f9648bababf994_MIT8_13-14F16-S17exp43.pdf#page=4), Junior Lab, revision 1.65 (3 September 2013), MIT OpenCourseWare 8.13–8.14, Fall 2016–Spring 2017, §II.1, p. 4, discussion before (6), for classical equipartition between the two field contributions.
