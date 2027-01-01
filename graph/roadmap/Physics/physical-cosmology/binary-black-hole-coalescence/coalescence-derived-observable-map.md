# Derived-observable map of a binary black-hole coalescence

The derived-observable map takes the component masses, remnant mass and spin, and redshift of a quasi-circular binary black-hole coalescence to eight quantities: detector-frame chirp mass, mass deficit, area margin, ISCO frequency, cycle count, band duration, ringdown frequency and damping time. The remnant mass and spin enter as inputs, for example from the [numerical-relativity coalescence problem](numerical-relativity-coalescence-problem.md).

**Units and domain.** Write $\mathbb R[U]$ for real numbers measured in the unit $U$, and $\mathbb R_{>0}[U]$ for positive ones. Choose one mass unit $U$, either the kilogram or the solar mass $M_\odot$. For gravitational constant $G>0$ and speed of light $c>0$, let $T=G/c^3$ and let $T_U$ be the number of seconds in $TU$. Thus $T_{\mathrm{kg}}$ uses the SI values of $G$ and $c$; for solar masses the example below uses the rounded value $T_{M_\odot}=4.925\times10^{-6}$.

Fix a detector-frame band $0<f_1<f_2$ in hertz. The source-frame component masses $m_1,m_2$ and remnant mass $M_f$, dimensionless remnant spin $\chi_f$ and redshift $z$ range over

$$
(m_1,m_2,M_f,\chi_f,z)\in P_U
= \mathbb R_{>0}[U]^3\times[0,0.99]\times[0,\infty).
$$

With the unit and band fixed, the map has type

$$
\Phi\colon P_U\longrightarrow
\mathbb R[U]^3\times\mathbb R[\mathrm{Hz}]\times\mathbb R\times
\mathbb R[\mathrm{s}]\times\mathbb R[\mathrm{Hz}]\times\mathbb R[\mathrm{s}].
$$

The formulas use numerical values in these units. Write $\mathcal M$ for the [chirp mass](chirp-mass.md) and use the [detector-frame mass convention](chirp-mass-of-a-binary.md). For the least-damped $(2,2,0)$ mode use the [Kerr ringdown fits](damped-kerr-ringdown-model.md) on $0\le\chi\le0.99$:

$$
F(\chi)=1.5251-1.1568(1-\chi)^{0.1292},\qquad
Q(\chi)=0.7000+1.4187(1-\chi)^{-0.4990}.
$$

The components, in order, are:

1. detector-frame chirp mass $\mathcal{M}_{\mathrm{det}} = \mathcal{M}((1+z)m_1,(1+z)m_2) = (1+z)\,\mathcal{M}(m_1,m_2)$;
2. mass deficit $\Delta M = m_1 + m_2 - M_f$;
3. area margin $\delta_A = M_f - \sqrt{m_1^2 + m_2^2}$;
4. gravitational-wave frequency at the Schwarzschild innermost stable circular orbit (ISCO) $f_{\mathrm{ISCO}} = \big(6^{3/2}\pi\, T_U (1 + z)(m_1 + m_2)\big)^{-1}$;
5. leading-order cycle count $N = \dfrac{(T_U \mathcal{M}_{\mathrm{det}})^{-5/3}}{32\pi^{8/3}}\big(f_1^{-5/3} - f_2^{-5/3}\big)$;
6. leading-order band duration $\Delta t = \dfrac{5}{256} (T_U\mathcal{M}_{\mathrm{det}})^{-5/3}\big((\pi f_1)^{-8/3} - (\pi f_2)^{-8/3}\big)$;
7. ringdown frequency $f_{220} = \dfrac{F(\chi_f)}{2\pi T_U (1 + z) M_f}$;
8. ringdown damping time $\tau_{220} = \dfrac{Q(\chi_f)}{\pi f_{220}}$.

**Model restrictions.** The formulas are defined on all of $P_U$. The spin interval restricts the use of the empirical fits in components 7 and 8. The mass deficit and area margin are signed masses; the [energy-balance bounds](radiated-energy-and-remnant-mass-bound.md) require the extra assumptions in (c).

Components 5 and 6 refer to the [leading-order chirp](leading-order-quadrupole-chirp.md) driven by [quadrupole radiation](quadrupole-luminosity-of-a-circular-binary.md), with detector-frame masses. For a chirp starting at frequency $f(0)$, require $f(0)\le f_1$ to cover the band. The count $N$ is dimensionless and $\Delta t$ is the difference $\tau(f_1)-\tau(f_2)$ of the model's times to coalescence. The conventional inspiral cutoff selects bands with $f_2\le f_{\mathrm{ISCO}}$; it gives no error bound. Above the cutoff the formulas still return values without truncating the band.

**Properties.** Keep the mass unit, spin and detector-frame band fixed. The following transformations concern the formulas on $P_U$, whether or not the band meets the cutoff.

- (a) *Redshift.* At fixed source-frame masses, replace $z$ by any $z'\ge 0$ and set $r=(1+z')/(1+z)$. This multiplies components 1 and 8 by $r$, leaves 2 and 3 unchanged, multiplies 4 and 7 by $r^{-1}$ and multiplies 5 and 6 by $r^{-5/3}$. Both $f_{\mathrm{ISCO}}/f_{220}$ and $f_{220}\tau_{220}=Q(\chi_f)/\pi$ are independent of $z$.
- (b) *Mass scaling.* At fixed redshift, replace $(m_1,m_2,M_f)$ by $(\lambda m_1,\lambda m_2,\lambda M_f)$ for any $\lambda>0$. This multiplies components 1 to 3 and 8 by $\lambda$, components 4 and 7 by $\lambda^{-1}$ and components 5 and 6 by $\lambda^{-5/3}$.
- (c) *Model conditions.* Under hypotheses (H1) to (H3) of the energy-balance page, with nonspinning initial holes and initial Bondi mass $M_i=m_1+m_2$, both $\Delta M\ge 0$ and $\delta_A\ge 0$. These are conditions on parameter values, not measurements.

**Example (GW150914).** At the published median source-frame values $m_1 = 36$, $m_2 = 29$, $M_f = 62$ (in $M_\odot$), $\chi_f = 0.67$, $z = 0.09$, with $T M_\odot = 4.925 \times 10^{-6}$ s and the band $f_1 = 35$ Hz, $f_2 = 150$ Hz, the map gives $\mathcal{M}_{\mathrm{det}} \approx 30.6\, M_\odot$, $\Delta M = 3\, M_\odot$, $\delta_A \approx 15.8\, M_\odot$, $f_{\mathrm{ISCO}} \approx 62$ Hz, $N \approx 8.4$, $\Delta t \approx 0.16$ s, $f_{220} \approx 250$ Hz and $\tau_{220} \approx 4.0$ ms (components 7 and 8 use the detector-frame remnant mass $(1 + z) M_f \approx 67.6\, M_\odot$ and the fit values $F(0.67) \approx 0.523$, $Q(0.67) \approx 3.17$). These numbers illustrate the map; they are not tests. The medians of separate marginal distributions are not a joint parameter point; the published radiated energy and remnant values were themselves obtained from numerical-relativity fits applied to the same posterior; and the published least-damped-mode prediction, $251 \pm 8$ Hz and $4.0 \pm 0.3$ ms, was computed from the posterior of $(M_f, \chi_f)$ with the same fits, so its agreement with components 7 and 8 checks the arithmetic, not general relativity. Single-point evaluations scatter within the quoted $\pm 8$ Hz: at that paper's detector-frame remnant median $68\, M_\odot$ ($62\, M_\odot$ in the source frame) the same fit gives about $248$ Hz. The chirp mass $\simeq 30\, M_\odot$ quoted in the discovery paper is a rough estimate from the observed frequency evolution, and the band 35 to 150 Hz lies mostly above $f_{\mathrm{ISCO}}$, outside the leading-order regime.

## Depends on

- [Chirp mass of a binary](chirp-mass-of-a-binary.md): source and detector frames
- [`Astrophysics.Binary.chirpMass`](chirp-mass.md): the mass function in component 1
- [Leading-order quadrupole chirp of a quasi-circular binary](leading-order-quadrupole-chirp.md): components 4 to 6
- [Radiated energy and the remnant-mass bound in a binary black-hole merger](radiated-energy-and-remnant-mass-bound.md): components 2 and 3 and property (c)
- [Damped Kerr ringdown model](damped-kerr-ringdown-model.md): components 7 and 8

## Proof depends on

- [`Astrophysics.Binary.chirpMass_redshift`](chirp-mass-redshift.md): detector-frame identity in component 1
- [`Astrophysics.Binary.chirpMass_scale`](chirp-mass-scale.md): homogeneity in property (b)
- [Radiated energy and the remnant-mass bound in a binary black-hole merger](radiated-energy-and-remnant-mass-bound.md): the bounds in property (c)

## Expansion

Give interval-arithmetic enclosures for all eight components on compact parameter boxes contained in $P_U$. Distinguish these deterministic bounds from uncertainty propagation using a joint posterior, which lies outside this graph.

## Sources

The fixed-band transformation laws (a) and (b) are derived here for this map. The following sources concern the GW150914 example and the ringdown fits.

- B. P. Abbott et al. (LIGO Scientific Collaboration and Virgo Collaboration), "Observation of Gravitational Waves from a Binary Black Hole Merger", *Physical Review Letters* 116 (2016), 061102, Table I and the source discussion (median parameters, 90% credible intervals, the chirp-mass estimate and the use of numerical-relativity fits for the remnant and radiated energy). [doi:10.1103/PhysRevLett.116.061102](https://doi.org/10.1103/PhysRevLett.116.061102)
- B. P. Abbott et al. (LIGO Scientific Collaboration and Virgo Collaboration), "Tests of General Relativity with GW150914", *Physical Review Letters* 116 (2016), 221101 (the detector-frame remnant mass and the least-damped-mode prediction from the remnant posterior). [doi:10.1103/PhysRevLett.116.221101](https://doi.org/10.1103/PhysRevLett.116.221101)
- E. Berti, V. Cardoso and C. M. Will, "Gravitational-wave spectroscopy of massive black holes with the space interferometer LISA", *Physical Review D* 73 (2006), 064030, Appendix E, Table VIII. [doi:10.1103/PhysRevD.73.064030](https://doi.org/10.1103/PhysRevD.73.064030)
