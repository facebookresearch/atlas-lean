# Mean-square thermal voltage after a measurement filter

The resistor's contribution to the output variance equals its classical noise level $4Rk_BT$ times the RC-weighted integrated squared gain $G$. Other noise in the instrument is not part of this prediction.

**Model.** Let $R,C,T,k_B>0$ be constant resistance (ohms), shunt capacitance (farads), absolute temperature (kelvins), and Boltzmann constant (joules per kelvin). Use ordinary frequency $f\geq0$ in hertz. Assume that the resistor is in thermal equilibrium, and use the one-sided convention for its [classical shunted voltage spectrum](johnson-noise-of-a-shunted-resistor-kt-over-c.md). Let $g$ be the nonnegative RMS voltage gain of a linear time-invariant measurement filter, with finite [RC-weighted integrated squared gain](rc-weighted-integrated-squared-gain.md) $G$. Assume the resistor's one-sided output spectral density is $g(f)^2$ times its input spectral density. The variance of this zero-mean component is the integral of its output density.

**Result.** In this model the output mean-square voltage attributable to the resistor is

$$
\int_0^\infty g(f)^2\,\frac{4Rk_BT}{1+(2\pi fRC)^2}\,df=4Rk_BT\,G.
$$

Indeed, $4Rk_BT$ is independent of frequency and the remaining integral is $G$. The density has units $\mathrm{V}^2/\mathrm{Hz}$ and the result has units $\mathrm{V}^2$. With zero gain it vanishes. With unit gain it reduces to the unfiltered value $k_BT/C$.

The equality is exact for the classical spectrum. Using that spectrum for an instrument assumes that $hf/(k_BT)$ is small across its effective passband, where $h$ is Planck's constant. The classical limit is $hf/(k_BT)\to0$, for instance $f\to0^+$ at fixed $T$; the cited equations give no uniform error bound over an arbitrary gain curve. A finite measurement record estimates the mean square and can include amplifier noise. Neither fact changes the integral identity.

## Depends on

- [Total Johnson noise on a shunted resistor is k_BT/C](johnson-noise-of-a-shunted-resistor-kt-over-c.md)
- [RC-weighted integrated squared voltage gain](rc-weighted-integrated-squared-gain.md)

## Proof depends on

- [Total Johnson noise on a shunted resistor is k_BT/C](johnson-noise-of-a-shunted-resistor-kt-over-c.md): the input density and the unit-gain case.
- [RC-weighted integrated squared voltage gain](rc-weighted-integrated-squared-gain.md): the integral after factoring out the classical noise level.

## Sources

- MIT Department of Physics, [*Johnson Noise and Shot Noise*](https://ocw.mit.edu/courses/8-13-14-experimental-physics-i-ii-junior-lab-fall-2016-spring-2017/26a060b7d4f0e546a3f9648bababf994_MIT8_13-14F16-S17exp43.pdf), §§II.1–II.2, Eqs. (7)–(9) (input spectrum and quantum scale) and (10)–(13) (gain, output spectral density and integrated mean square), pp. 4–5.
