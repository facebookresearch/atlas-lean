# Half-line heat problem with sinusoidal surface temperature

Let $x\ge 0$ measure depth below the surface, $t$ denote time, and $k>0$ be the constant thermal diffusivity. For angular frequency $\omega>0$ and surface amplitude $A_0>0$, the zero-mean boundary forcing problem is

$$u_t=k u_{xx}\quad(x>0),\qquad u(0,t)=A_0\cos(\omega t).$$

The steady periodic response sought here is bounded at depth and has the form $u(x,t)=V(x)\cos(\omega t)+W(x)\sin(\omega t)$. No initial temperature profile is prescribed. In complex notation the corresponding problem uses $h(x,t)=X(x)e^{i\omega t}$ with $u=\operatorname{Re}h$, $h_t=k h_{xx}$, $X(0)=A_0$ and $X$ bounded as $x\to\infty$.

## Depends on

- [Partial derivative along a coordinate axis](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md): derivatives are taken in time or depth separately.
- [Angular frequency ω = 2πν of a frequency ν](../../waves-and-acoustics/frequency-wavenumber-and-wavelength/angular-frequency.md)
- [Sinusoidal waveform of a peak phasor](../../electromagnetism-and-circuits/circuit-theory/average-power-of-sinusoidal-signals/peak-waveform.md): at each depth the real temperature is the peak waveform of the complex amplitude $X(x)$.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §5.3.2, Figure 5.5 and equations (5.11)–(5.12), p. 290; boundedness of the depth amplitude, p. 291.
