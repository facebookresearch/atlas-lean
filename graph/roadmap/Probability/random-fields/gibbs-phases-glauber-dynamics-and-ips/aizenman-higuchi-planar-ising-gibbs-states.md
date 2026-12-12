# Aizenman-Higuchi theorem on Gibbs states of the two-dimensional Ising model

Below the critical temperature, every Gibbs state of the two-dimensional Ising model is a mixture of the plus and minus phases.

**Theorem (Aizenman–Higuchi).** Consider the nearest-neighbour ferromagnetic Ising model on $\mathbb Z^2$ with coupling $J>0$, zero external field and inverse temperature $\beta>\beta_c$, where $\beta_c$ is the critical inverse temperature. Let $\mu^+_\beta$ and $\mu^-_\beta$ be the infinite-volume plus and minus states, obtained as weak limits of finite-volume Gibbs measures with plus and minus boundary conditions. Then every Gibbs measure $\mu$ for this model (every probability measure on $\{-1,+1\}^{\mathbb Z^2}$ satisfying the Dobrushin–Lanford–Ruelle equations) is of the form

$$\mu=\alpha\,\mu^+_\beta+(1-\alpha)\,\mu^-_\beta\qquad\text{for some }\alpha\in[0,1].$$

In particular, every Gibbs measure is translation invariant.

## Expansion

Recall the plus and minus states, their extremality and translation invariance from FKG monotonicity. Show that in an extremal Gibbs state, almost surely either plus or minus spins percolate in the star sense around every box, using Russo-type arguments and planar duality. Prove that percolation of plus circuits around boxes forces the restriction of the state to agree with the plus state locally, so extremal states are plus or minus. Conclude by the extremal decomposition of Gibbs measures.

## Depends on

- [DLR state of the Ising model on $\mathbb{Z}^d$](../../../StatisticalMechanics/gibbs-states-and-phase-transitions/dlr-states-of-the-ising-model/is-dlrstate.md)
- [Infinite-volume plus state as a subsequential weak limit](../../../StatisticalMechanics/gibbs-states-and-phase-transitions/dlr-states-of-the-ising-model/plus-state.md)
- [Critical inverse temperature from spontaneous magnetization](../../../StatisticalMechanics/gibbs-states-and-phase-transitions/phase-transition-of-the-ising-model/beta-c.md)

## Proof depends on

- [The plus state is a Gibbs (DLR) state](../../../StatisticalMechanics/gibbs-states-and-phase-transitions/dlr-states-of-the-ising-model/plus-state-is-dlr.md)
- [FKG inequality](../../../StatisticalMechanics/correlation-inequalities/ifk-ising-prob-positively-associated.md)
- [Convexity of the set of DLR states](../../../StatisticalMechanics/gibbs-states-and-phase-transitions/dlr-states-of-the-ising-model/convex-is-dlrstate.md)

## Sources

- M. Aizenman, Translation invariance and instability of phase coexistence in the two dimensional Ising system, Communications in Mathematical Physics 73 (1980), 83-94, <https://doi.org/10.1007/BF01942696>.
- H.-O. Georgii and Y. Higuchi, Percolation and number of phases in the two-dimensional Ising model, Journal of Mathematical Physics 41 (2000), 1153-1169, <https://doi.org/10.1063/1.533182>.
