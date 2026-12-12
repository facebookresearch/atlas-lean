# Continuity of the Ising spontaneous magnetization at the critical point

For the Ising model on $\mathbb Z^d$ with $d\ge3$, the spontaneous magnetization vanishes at the critical point, so the phase transition is continuous.

**Theorem (Aizenman–Duminil-Copin–Sidoravicius).** Let $d\ge3$ and consider the nearest-neighbour ferromagnetic Ising model on $\mathbb Z^d$ with zero external field. Let $m^*(\beta)=\langle\sigma_0\rangle^+_\beta$ be the spontaneous magnetization, the expectation of the spin at the origin in the infinite-volume plus state, and let $\beta_c=\inf\{\beta:m^*(\beta)>0\}$. Then

$$m^*(\beta_c)=0 .$$

Consequently the plus and minus states coincide at $\beta_c$, there is a unique Gibbs measure at criticality, and $m^*$ is continuous on $[0,\infty)$.

## Expansion

Define the free-state long-range-order parameter as the infimum over finite boxes B of the expected squared block average of spins in the free state, and recall that it is at most m*(beta). Prove, via the random current representation and uniqueness of the infinite cluster of the duplicated current, the criterion of Aizenman-Duminil-Copin-Sidoravicius: if this parameter vanishes at beta_c, then m*(beta_c) = 0 and the Gibbs state at beta_c is unique; equality of the two order parameters is not used. Verify the hypothesis for the nearest-neighbour model in d >= 3 by the Frohlich-Simon-Spencer Gaussian domination bound for reflection-positive interactions on tori, whose nonzero modes are controlled by the transient random walk energy, and pass from beta < beta_c to beta_c by monotonicity in beta as in the corollary for transient reflection-positive models.

## Depends on

- [Spontaneous magnetization of the Ising model](../../../StatisticalMechanics/gibbs-states-and-phase-transitions/phase-transition-of-the-ising-model/magnetization.md)
- [Critical inverse temperature from spontaneous magnetization](../../../StatisticalMechanics/gibbs-states-and-phase-transitions/phase-transition-of-the-ising-model/beta-c.md)

## Proof depends on

- [Switching lemma for multigraph currents](../../../StatisticalMechanics/random-currents-and-sharpness/random-currents-and-the-switching-lemma/switching-lemma.md)
- [Fröhlich–Simon–Spencer infrared bound and long-range order in d >= 3](../../../StatisticalMechanics/continuous-spin-and-continuum-models/mermin-wagner-and-continuous-spins/frohlich-simon-spencer-infrared-bound.md)
- [Spontaneous magnetization of the Ising model](../../../StatisticalMechanics/gibbs-states-and-phase-transitions/phase-transition-of-the-ising-model/magnetization.md)

## Sources

- M. Aizenman, H. Duminil-Copin and V. Sidoravicius, Random currents and continuity of Ising model's spontaneous magnetization, Communications in Mathematical Physics 334 (2015), 719-742, <https://doi.org/10.1007/s00220-014-2093-y>.
