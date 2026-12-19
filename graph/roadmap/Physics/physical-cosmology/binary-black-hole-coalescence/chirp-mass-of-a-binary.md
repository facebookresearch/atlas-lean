# Chirp mass of a binary

The chirp mass is the combination of two masses that sets the leading-order frequency evolution of an inspiralling binary.

For real masses $m_1, m_2$ let $M = m_1 + m_2$ be the total mass and $\eta = m_1 m_2 / M^2$ the symmetric mass ratio. The *chirp mass* is

$$
\mathcal{M}(m_1, m_2) = \eta^{3/5} M ,
$$

with the real power $\eta^{3/5}$. The mass formulas and their physical interpretation apply to positive component masses.

## Remarks

The source's claims beyond the statement above. Throughout, $m_1, m_2 > 0$ and $\mu = m_1 m_2 / M$ is the reduced mass.

- $\mathcal{M}$ equals [$(m_1 m_2)^{3/5}/(m_1 + m_2)^{1/5}$](chirp-mass-eq-component.md) and [$\mu^{3/5} M^{2/5}$](chirp-mass-eq-reduced.md).
- $\mathcal{M}$ is [symmetric in $(m_1, m_2)$](chirp-mass-comm.md) and [positively homogeneous of degree one](chirp-mass-scale.md). In particular [the detector-frame chirp mass, computed from the masses $(1+z)m_1$ and $(1+z)m_2$, is $(1+z)\mathcal{M}$](chirp-mass-redshift.md) for $z > -1$.
- [$\mathcal{M} \le 4^{-3/5} M$, with equality exactly for equal masses](chirp-mass-bound.md).
- For $m_1 \ge m_2$, [$M = \eta^{-3/5}\mathcal{M}$ and $m_{1,2} = \tfrac12 M\big(1 \pm \sqrt{1 - 4\eta}\big)$](chirp-mass-recover.md). Conversely, [every chirp mass $c > 0$ and every $\eta \in (0, \tfrac14]$ come from some pair](exists-components-of-chirp-mass.md), and [the chirp mass alone does not determine the pair](chirp-mass-not-identifying.md).
- [$\mathcal{M}^{10/3} = \mu^2 M^{4/3}$](chirp-mass-rpow-ten-thirds.md), the combination that appears in the quadrupole luminosity of a circular binary.

## Sources

- L. S. Finn and D. F. Chernoff, "Observing binary inspiral in gravitational radiation: One interferometer", *Physical Review D* 47 (1993), 2198–2219. [doi:10.1103/PhysRevD.47.2198](https://doi.org/10.1103/PhysRevD.47.2198)
- C. Cutler and É. É. Flanagan, "Gravitational waves from merging compact binaries: How accurately can one extract the binary's parameters from the inspiral waveform?", *Physical Review D* 49 (1994), 2658–2697. [doi:10.1103/PhysRevD.49.2658](https://doi.org/10.1103/PhysRevD.49.2658); [arXiv:gr-qc/9402014v1](https://arxiv.org/abs/gr-qc/9402014v1), §II.C, Eq. (16) (the chirp mass $\mu^{3/5} M^{2/5}$ as the mass parameter of the frequency evolution) and Eq. (19) (the waves reveal the redshifted chirp mass and reduced mass, $(1+z)$ times their true values), pp. 15–16.
- B. P. Abbott et al. (LIGO Scientific Collaboration and Virgo Collaboration), "Observation of Gravitational Waves from a Binary Black Hole Merger", *Physical Review Letters* 116 (2016), 061102 (the chirp-mass formula and the detector-frame convention). [doi:10.1103/PhysRevLett.116.061102](https://doi.org/10.1103/PhysRevLett.116.061102)
