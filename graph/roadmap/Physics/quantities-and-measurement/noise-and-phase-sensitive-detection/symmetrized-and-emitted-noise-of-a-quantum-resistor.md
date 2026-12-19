# Symmetrized and emitted noise of a quantum resistor

Represent an ohmic resistor of resistance $R>0$ by a semi-infinite, lossless, nondispersive quantum transmission line of characteristic impedance $R$ with an open end. Take its field in thermal equilibrium at absolute temperature $T>0$. Let $C$ be the ordered spectrum of the voltage at the open end, with positive Fourier exponent. For $f>0$ in hertz write $x=hf/(k_BT)$, where $h$ and $k_B$ are the Planck and Boltzmann constants.

The two sides obey detailed balance, $C(f)=e^x C(-f)$. The one-sided symmetrized density differs from the Johnson–Nyquist emission density by

$$
S_{\mathrm{sym}}(f)=2Rhf\,\coth(x/2)=S_{\mathrm{em}}(f)+2Rhf.
$$

The term $2Rhf$ is the zero-point contribution in this one-sided convention, not additional emitted power per hertz.

## Depends on

- [One-sided voltage noise conventions](one-sided-voltage-noise-conventions.md)
- [Johnson–Nyquist emission and classical band noise](johnson-nyquist-emission-and-classical-band-noise.md)
- [Characteristic impedance of a lossless line](../../electromagnetism-and-circuits/circuit-theory/transmission-line-waves-termination-and-reflecti/characteristic-impedance.md)

## Proof depends on

- [Zero load current gives equal forward and backward amplitudes](../../electromagnetism-and-circuits/circuit-theory/transmission-line-waves-termination-and-reflecti/open-circuit-reflection.md)
- [Bose–Einstein occupation of independent modes](../../../StatisticalMechanics/quantum-statistical-mechanics/quantum-gases-and-condensation/bose-einstein-occupation-of-independent-modes.md)
- [Zero Point Oscillator Energy](../../../Chemistry/chemical-thermodynamics/quantum-statistics-and-fluctuations/zero-point-oscillator-energy.md)

## Expansion

Use the open-end boundary condition to obtain the oscillator expansion of the terminal voltage. Compute the positive and negative frequency weights from the two orderings of the creation and annihilation operators. Pass to the continuum spectrum and compare the weights at opposite frequencies before taking their sum.

## Sources

- A. A. Clerk et al., [*Introduction to quantum noise, measurement, and amplification*](https://arxiv.org/pdf/0810.4729v2#page=7), *Rev. Mod. Phys.* 82 (2010), 1155–1208, arXiv:0810.4729v2, §II.B, (2.7) and (2.16), for detailed balance and two-sided symmetrization; Appendix D.3, pp. 70–71, (D31)–(D43), for the open line, the sign of the emission frequency and the one-sided sum and difference.
