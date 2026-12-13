# Derived-observable map of a binary black-hole coalescence

The derived-observable map sends the source parameters of a quasi-circular binary black-hole coalescence (component masses, remnant mass and spin, redshift) to quantities computed from them by the model pages of this folder: detector-frame chirp mass, mass deficit, area margin, ISCO frequency, leading-order cycle count and least-damped ringdown frequency and damping time.

Let $G, c > 0$ and fix a frequency band $0 < f_1 < f_2$. The *parameter domain* is

$$
P = \{ (m_1, m_2, M_f, \chi_f, z) : m_1, m_2, M_f > 0,\ 0 \le \chi_f \le 0.99,\ z \ge 0 \} .
$$

The *derived-observable map* $\Phi \colon P \to \mathbb{R}^8$ has the components below, where $\mathcal{M}(m_1, m_2)$ is the [chirp mass](chirp-mass-of-a-binary.md), $F(\chi) = 1.5251 - 1.1568(1 - \chi)^{0.1292}$ and $Q(\chi) = 0.7000 + 1.4187(1 - \chi)^{-0.4990}$ are the least-damped-mode fits of the [damped Kerr ringdown model](damped-kerr-ringdown-model.md), and $T = G/c^3$:

1. detector-frame chirp mass $\mathcal{M}_{\mathrm{det}} = (1 + z)\,\mathcal{M}(m_1, m_2)$;
2. mass deficit $\Delta M = m_1 + m_2 - M_f$;
3. area margin $\delta_A = M_f - \sqrt{m_1^2 + m_2^2}$;
4. ISCO frequency $f_{\mathrm{ISCO}} = \big(6^{3/2}\pi\, T (1 + z)(m_1 + m_2)\big)^{-1}$;
5. leading-order cycle count $N = \dfrac{(T \mathcal{M}_{\mathrm{det}})^{-5/3}}{32\pi^{8/3}}\big(f_1^{-5/3} - f_2^{-5/3}\big)$;
6. leading-order band duration $\Delta t = \dfrac{5}{256} (T\mathcal{M}_{\mathrm{det}})^{-5/3}\big((\pi f_1)^{-8/3} - (\pi f_2)^{-8/3}\big)$;
7. ringdown frequency $f_{220} = \dfrac{F(\chi_f)}{2\pi T (1 + z) M_f}$;
8. ringdown damping time $\tau_{220} = \dfrac{Q(\chi_f)}{\pi f_{220}}$.

Components 5 and 6 are the cycle count and the elapsed time between the band edges $f_1$ and $f_2$ of the [leading-order chirp](leading-order-quadrupole-chirp.md) (component 6 is the difference $\tau(f_1) - \tau(f_2)$ of its times to coalescence, not itself a time to coalescence), and components 2 and 3 are the quantities bounded by the [energy-balance page](radiated-energy-and-remnant-mass-bound.md).

**Properties.**

- (a) *Redshift.* At fixed source-frame masses and spin, component 1 and component 8 are proportional to $1 + z$, components 4 and 7 are inversely proportional to $1 + z$, and components 2 and 3 do not depend on $z$. Hence $f_{\mathrm{ISCO}}/f_{220}$ and $f_{220}\tau_{220} = Q(\chi_f)/\pi$ do not depend on $z$.
- (b) *Scaling.* Replacing $(m_1, m_2, M_f)$ by $\lambda(m_1, m_2, M_f)$ with $\lambda > 0$ multiplies components 1 to 3 and 8 by $\lambda$ and divides 4 and 7 by $\lambda$; components 5 and 6 change through $\mathcal{M}_{\mathrm{det}}^{-5/3}$ at fixed band.
- (c) *Model conditions.* Under the hypotheses of the energy-balance page with nonspinning components and $M_i = m_1 + m_2$, $\Delta M \ge 0$ and $\delta_A \ge 0$ on the image of physically realized parameters; these are conditions on parameter values, not measurements.

**Example (GW150914).** At the published median source-frame values $m_1 = 36$, $m_2 = 29$, $M_f = 62$ (in $M_\odot$), $\chi_f = 0.67$, $z = 0.09$, with $T M_\odot = 4.925 \times 10^{-6}$ s and the band $f_1 = 35$ Hz, $f_2 = 150$ Hz, the map gives $\mathcal{M}_{\mathrm{det}} \approx 30.6\, M_\odot$, $\Delta M = 3\, M_\odot$, $\delta_A \approx 15.8\, M_\odot$, $f_{\mathrm{ISCO}} \approx 62$ Hz, $N \approx 8.4$, $\Delta t \approx 0.16$ s, $f_{220} \approx 250$ Hz and $\tau_{220} \approx 4.0$ ms (components 7 and 8 use the detector-frame remnant mass $(1 + z) M_f \approx 67.6\, M_\odot$ and the fit values $F(0.67) \approx 0.523$, $Q(0.67) \approx 3.17$). These numbers illustrate the map; they are not tests. The medians of separate marginal distributions are not a joint parameter point; the published radiated energy and remnant values were themselves obtained from numerical-relativity fits applied to the same posterior; and the published least-damped-mode prediction, $251 \pm 8$ Hz and $4.0 \pm 0.3$ ms, was computed from the posterior of $(M_f, \chi_f)$ with the same fits, so its agreement with components 7 and 8 checks the arithmetic, not general relativity. Single-point evaluations scatter within the quoted $\pm 8$ Hz: at that paper's detector-frame remnant median $68\, M_\odot$ ($62\, M_\odot$ in the source frame) the same fit gives about $248$ Hz. The chirp mass $\simeq 30\, M_\odot$ quoted in the discovery paper is a rough estimate from the observed frequency evolution, and the band 35 to 150 Hz lies mostly above $f_{\mathrm{ISCO}}$, outside the leading-order regime.

## Depends on

- [Chirp mass of a binary](chirp-mass-of-a-binary.md): component 1
- [Leading-order quadrupole chirp of a quasi-circular binary](leading-order-quadrupole-chirp.md): components 4 to 6
- [Radiated energy and the remnant-mass bound in a binary black-hole merger](radiated-energy-and-remnant-mass-bound.md): components 2 and 3 and property (c)
- [Damped Kerr ringdown model](damped-kerr-ringdown-model.md): components 7 and 8

## Proof depends on

- [Chirp mass of a binary](chirp-mass-of-a-binary.md): homogeneity of the chirp mass in property (b)
- [Radiated energy and the remnant-mass bound in a binary black-hole merger](radiated-energy-and-remnant-mass-bound.md): the bounds behind property (c)

## Expansion

This node is to be refined before it is a task. Properties (a) and (b) follow by inspection of the formulas. A good expansion adds: a statement of the unit conventions as a typed map (masses in kilograms or solar masses with the stated value of $G M_\odot / c^3$, frequencies in hertz); the domain restrictions under which each component is meaningful ($\chi_f \le 0.99$ for the fits, $f_2 \le f_{\mathrm{ISCO}}$ for the leading-order components to be a controlled approximation); interval-arithmetic enclosures of $\Phi$ on boxes of parameters, which is how published credible intervals can be pushed through the map without treating medians as a joint point; and a separate statement that uncertainty propagation requires the joint posterior, which lies outside the graph.

## Sources

- B. P. Abbott et al. (LIGO Scientific Collaboration and Virgo Collaboration), "Observation of Gravitational Waves from a Binary Black Hole Merger", *Physical Review Letters* 116 (2016), 061102, Table I and the source discussion (median parameters, 90% credible intervals, the chirp-mass estimate and the use of numerical-relativity fits for the remnant and radiated energy). [doi:10.1103/PhysRevLett.116.061102](https://doi.org/10.1103/PhysRevLett.116.061102)
- B. P. Abbott et al. (LIGO Scientific Collaboration and Virgo Collaboration), "Tests of General Relativity with GW150914", *Physical Review Letters* 116 (2016), 221101 (the detector-frame remnant mass and the least-damped-mode prediction from the remnant posterior). [doi:10.1103/PhysRevLett.116.221101](https://doi.org/10.1103/PhysRevLett.116.221101)
- E. Berti, V. Cardoso and C. M. Will, "Gravitational-wave spectroscopy of massive black holes with the space interferometer LISA", *Physical Review D* 73 (2006), 064030, Appendix E, Table VIII. [doi:10.1103/PhysRevD.73.064030](https://doi.org/10.1103/PhysRevD.73.064030)
