# Total Johnson noise on a shunted resistor is k_BT/C

In the ideal classical model of a resistor shunted by a capacitance $C$, integrating the one-sided voltage spectrum over all positive frequencies gives $k_BT/C$. This is an identity for the model spectrum, not an assertion that a real resistor's noise stays classical and white at arbitrarily high frequencies.

Let $R, C > 0$, $T > 0$ and $k_B > 0$. A resistor whose open-circuit noise EMF has the classical one-sided spectral density $4k_BTR$ (the [Johnson–Nyquist density](johnson-nyquist-emission-and-classical-band-noise.md) for $hf \ll k_BT$) is connected in parallel with a capacitor $C$, as the cable capacitance of a measurement shunts it. The voltage across the capacitor then has one-sided spectral density

$$
S(f) = \frac{4k_BTR}{1 + (2\pi f RC)^2}, \qquad f \ge 0.
$$

**Theorem.** $S$ is integrable on $[0, \infty)$ and

$$
\int_0^\infty \frac{4k_BTR}{1 + (2\pi f RC)^2}\, df = \frac{k_BT}{C}.
$$

More generally, for $0 \le f_1 \le f_2$ the mean-square voltage in the band $[f_1, f_2]$ is $\frac{2k_BT}{\pi C}\big(\arctan(2\pi f_2RC) - \arctan(2\pi f_1RC)\big)$, and the band $[0, f_c]$ with $f_c = 1/(2\pi RC)$ holds exactly half of the total.

The limit in this integral sends the upper integration frequency to infinity at fixed $R,C,T,k_B$ in the classical RC model. It is not the low-frequency limit of the input spectrum: a real resistor need not have classical white noise over that whole interval. Each band integral, like the total, is a variance in square volts, not the RMS voltage or a finite-record observation. By the theorem, in the model, $\tfrac12 C\langle V^2\rangle = \tfrac12 k_BT$: at fixed temperature the total variance is independent of $R$, although the bandwidth is not. The density $S$ itself is the low-pass response $|1/(1 + 2\pi i f RC)|^2$ applied to $4k_BTR$.

## Depends on

- [Johnson–Nyquist emission and classical band noise](johnson-nyquist-emission-and-classical-band-noise.md): the classical one-sided density and its convention for integrating noise over a frequency band.

## Proof depends on

None.

## Expansion

Substitute $u = 2\pi f RC$: the integral is $\frac{4k_BTR}{2\pi RC}\int_0^\infty \frac{du}{1 + u^2} = \frac{2k_BT}{\pi C}\cdot\frac{\pi}{2}$. The band formula is the same antiderivative evaluated at the band edges, and $\arctan 1 = \pi/4$ gives the half-power statement.

## Sources

- MIT Department of Physics, *Johnson Noise and Shot Noise* (Junior Lab lab guide), MIT OpenCourseWare 8.13–8.14, Fall 2016–Spring 2017, [course resource](https://ocw.mit.edu/courses/8-13-14-experimental-physics-i-ii-junior-lab-fall-2016-spring-2017/resources/mit8_13-14f16-s17exp43/), Eqs. (6)–(8) and Fig. 2 (resistor shunted by cable capacitance), and Eq. (9) with the paragraph before it, p. 4 (the classical density holds only for $hf \ll k_BT$).
