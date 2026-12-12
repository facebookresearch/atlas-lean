# The Langevin case and the Jarzynski relation

This node records the two parts of the source's treatment that the master-equation pages beside it do not cover.

**The overdamped Langevin case.** Seifert states the integral fluctuation theorem for an overdamped Langevin particle as well as for a master equation. Carrying it over needs the Einstein relation between mobility and noise strength, the Stratonovich convention under which the heat along a trajectory is defined, and regularity of the solution $p$ of the Fokker–Planck equation, all as explicit hypotheses rather than as background. A good expansion states that model and its total entropy production precisely, and gives the theorem for it, rather than asserting that the discrete statement transfers.

**The Jarzynski relation.** With energies $E_\lambda$ on the state space, rates satisfying detailed balance with respect to $e^{-\beta E_\lambda}$ at each $\lambda$, and $p_0$ the equilibrium law at $\lambda(0)$, replacing the actual final law $p(\cdot, t)$ by the equilibrium law of the final energy turns the fluctuation theorem into $E[e^{-\beta W}] = e^{-\beta\Delta F}$. This is a different functional from $\Delta s_{\mathrm{tot}}$, as the source notes, so a good expansion defines the work $W$ along a trajectory and the free-energy difference $\Delta F$, states those three hypotheses, and derives the relation rather than quoting it.

## Depends on

- [Trajectory entropies of a driven master equation](trajectory-entropies-of-a-driven-master-equation.md)
- [Integral fluctuation theorem for total entropy production](integral-fluctuation-theorem-with-absolute-irreversibility.md)

## Proof depends on

None.

## Expansion

1. The overdamped Langevin model: the equation of motion, the Einstein relation, the Stratonovich heat, the regularity hypotheses on $p$, and the resulting total entropy production.
2. The integral fluctuation theorem in that model, with the same absolutely irreversible correction where the reversed path measure has a singular part.
3. The work $W$ and the free-energy difference $\Delta F$ for a driven master equation with energies $E_\lambda$, under detailed balance at each $\lambda$ and equilibrium initial law.
4. The Jarzynski relation $E[e^{-\beta W}] = e^{-\beta\Delta F}$ as a consequence, with its own absolutely irreversible correction where it applies.

## Sources

- U. Seifert, Entropy production along a stochastic trajectory and an integral fluctuation theorem, Phys. Rev. Lett. 95 (2005), 040602, Eq. (19) (the Langevin case and the Jarzynski relation there). <https://arxiv.org/abs/cond-mat/0503686>
- Y. Murashita, K. Funo and M. Ueda, Nonequilibrium equalities in absolutely irreversible processes, Phys. Rev. E 90 (2014), 042110 (the absolutely irreversible corrections to the nonequilibrium equalities). <https://arxiv.org/abs/1401.4494>
