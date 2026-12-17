# Johnson–Nyquist noise spectral density

In thermal equilibrium at temperature $T$, the open-circuit voltage fluctuations of a resistor $R$ have one-sided spectral density $4k_BTR$ in the classical regime $hf \ll k_BT$, independent of the conductor's material and carrier properties.

Let a two-terminal linear resistor of resistance $R > 0$ be in thermal equilibrium at absolute temperature $T > 0$, and let $k_B$ be Boltzmann's constant and $h$ Planck's constant. Its open-circuit terminal voltage is modelled as a stationary, zero-mean random process; $S_V(f)$ denotes its one-sided power spectral density, so that the mean-square voltage passed by an ideal band filter $[f_1, f_2]$ is $\int_{f_1}^{f_2} S_V(f)\, df$.

**Theorem (Nyquist).** Under these hypotheses,

$$
S_V(f) = 4R\,\frac{hf}{e^{hf/k_BT} - 1},
$$

and in the classical limit $hf/k_BT \to 0$ this becomes the frequency-independent value $S_V(f) = 4k_BTR$; in particular the mean-square noise voltage in a band of width $\Delta f$ well below $k_BT/h$ is $4k_BTR\,\Delta f$.

Assumptions: thermal equilibrium of the resistor and of every circuit element it exchanges energy with; linear, reciprocal, lossless interconnections; a single resistor temperature. The formula holds for any conductor, which is why the noise measures $k_B$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Nyquist's argument connects two equal resistors $R$ by a lossless transmission line of length $\ell$ and wave speed $v$, matched at both ends. A good expansion adds these pages:

1. **Normal modes of a shorted lossless line.** After shorting both ends, the line's modes are standing waves with frequencies $f_j = jv/(2\ell)$, so the number of modes in $[f, f + \Delta f]$ is $2\ell\Delta f / v$ up to $O(1)$.
2. **Mean energy per mode.** In equilibrium each mode carries mean energy $hf/(e^{hf/k_BT} - 1)$, which tends to $k_BT$ (equipartition) as $hf/k_BT \to 0$.
3. **Energy balance on the matched line.** Each resistor delivers its noise power into the line; with matched terminations, the band holds energy $(2\ell\Delta f/v)\,\bar\varepsilon(f)$, half of it travelling in each direction, so each direction carries half of that energy per transit time $\ell/v$, that is $\bar\varepsilon(f)\,\Delta f$.
4. **Matched-source power.** A source of EMF spectral density $S_V$ and internal resistance $R$ delivers $S_V\,\Delta f/(4R)$ into a matched load $R$; equating with step 3 gives $S_V = 4R\,\bar\varepsilon(f)$.
5. **Second-law step.** Detailed balance requires the power each resistor sends to equal what it absorbs in every band, so the result is independent of the conductor's composition.

Each step needs the spectral-density formalism for stationary processes; step 2 needs the canonical ensemble of a harmonic oscillator.

## Sources

- MIT Department of Physics, *Johnson Noise and Shot Noise* (Junior Lab lab guide), MIT OpenCourseWare 8.13–8.14, Fall 2016–Spring 2017, [course resource](https://ocw.mit.edu/courses/8-13-14-experimental-physics-i-ii-junior-lab-fall-2016-spring-2017/resources/mit8_13-14f16-s17exp43/), Section II.1, Eqs. (6) and (9).
- H. Nyquist, *Thermal agitation of electric charge in conductors*, Physical Review 32(1), 110–113 (1928), [doi:10.1103/PhysRev.32.110](https://doi.org/10.1103/PhysRev.32.110).
- J. B. Johnson, *Thermal agitation of electricity in conductors*, Physical Review 32(1), 97–109 (1928), [doi:10.1103/PhysRev.32.97](https://doi.org/10.1103/PhysRev.32.97).
