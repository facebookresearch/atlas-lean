# The Langevin case and the Jarzynski relation

This node records two further parts of the source's treatment: its overdamped Langevin model, and the Jarzynski relation for a driven master equation.

**The overdamped Langevin case.** Seifert states the integral fluctuation theorem for an overdamped Langevin particle as well as for a master equation. Carrying it over needs the Einstein relation between mobility and noise strength, the Stratonovich convention under which the heat along a trajectory is defined, and regularity of the solution $p$ of the Fokker–Planck equation, all as explicit hypotheses rather than as background. A good expansion states that model and its total entropy production precisely, and gives the theorem for it, rather than asserting that the discrete statement transfers.

**The Jarzynski relation.** Let $\beta > 0$, and let the energies $E_\lambda$ on the state space be finite and such that $\tau \mapsto E_{\lambda(\tau)}(n)$ is piecewise $C^1$ for every state $n$. The work along a trajectory is $W = \int_0^t (\partial_\tau E_{\lambda(\tau)})(n(\tau))\,\mathrm{d}\tau$; an arbitrary protocol need not have this derivative, so this convention is part of the hypotheses. With rates satisfying detailed balance with respect to $e^{-\beta E_\lambda}$ at each $\lambda$, and $p_0$ the equilibrium law at $\lambda(0)$, replacing the actual final law $p(\cdot, t)$ by the equilibrium law of the final energy turns the fluctuation theorem into $E[e^{-\beta W}] = e^{-\beta\Delta F}$. This is a different functional from $\Delta s_{\mathrm{tot}}$, as the source notes. The discrete-time version follows from the [Crooks fluctuation theorem for work between equilibrium ensembles](../jarzynski-and-crooks-relations/crooks-fluctuation-theorem.md), and the isolated-Hamiltonian version is the [Jarzynski nonequilibrium work equality for isolated Hamiltonian dynamics](../jarzynski-equality/jarzynski.md). What this node adds is the continuous-time master equation rather than discrete-time kernels. Under these hypotheses the relation holds with equality and no correction term: on a finite state space the Gibbs weights are positive, so both the forward initial law and the reversed one charge every state, and detailed balance makes $r_\lambda(n, m) > 0$ exactly when $r_\lambda(m, n) > 0$, so the reflected reference law is absolutely continuous with respect to $P$. A good expansion defines $W$ and the free-energy difference $\Delta F$, states these hypotheses, and derives the equality.

## Depends on

- [Trajectory entropies of a driven master equation](trajectory-entropies-of-a-driven-master-equation.md)
- [Overdamped and underdamped Langevin stochastic dynamics](../langevin-fokker-planck-and-linear-response/confining-langevin-well-posedness-and-gibbs-equilibrium.md)
- [Detailed balance](../../../Probability/markov-chains/finite-continuous-time-markov-chains/stationarity-and-detailed-balance-for-finite-con/is-detailed-balance.md)

## Proof depends on

- [The reverse path density is the exponential of minus the total entropy production](reverse-path-density-is-exponential-entropy.md)

## Expansion

1. The overdamped Langevin model: the equation of motion, the Einstein relation, the Stratonovich heat, the regularity hypotheses on $p$, and the resulting total entropy production.
2. The integral fluctuation theorem in that model, which for an arbitrary initial law keeps the absolutely irreversible correction.
3. The work $W$ and the free-energy difference $\Delta F$ for a driven master equation with $\beta > 0$ and finite energies $E_\lambda$ that are piecewise $C^1$ along the protocol, under detailed balance at each $\lambda$ and equilibrium initial law.
4. The Jarzynski relation $E[e^{-\beta W}] = e^{-\beta\Delta F}$ as a consequence, with equality under these hypotheses.

## Sources

- U. Seifert, Entropy production along a stochastic trajectory and an integral fluctuation theorem, Phys. Rev. Lett. 95 (2005), 040602, Eq. (19) (the Jarzynski relation in the colloidal, Langevin case). For the master-equation version Seifert defers to U. Seifert, J. Phys. A 37 (2004), L517. <https://arxiv.org/abs/cond-mat/0503686>
- Y. Murashita, K. Funo and M. Ueda, Nonequilibrium equalities in absolutely irreversible processes, Phys. Rev. E 90 (2014), 042110 (the absolutely irreversible corrections to the nonequilibrium equalities). <https://arxiv.org/abs/1401.4494>
