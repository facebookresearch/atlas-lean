# Trajectory entropies of a driven master equation

Fix a finite state space and time-dependent rates $r_{\lambda(\tau)}(n, m)$ for $0 \le \tau \le t$, with a reversible transition graph: $r_\lambda(m, n) > 0$ whenever $r_\lambda(n, m) > 0$. Let $p(n, \tau)$ solve the master equation from an initial law $p_0$, and let $\Omega$ be the space of trajectories $n(\tau)$ on $[0, t]$, carrying the forward path law $P$.

Along a trajectory, the three entropies are

- the **system entropy change** $\Delta s = -\ln p(n(t), t) + \ln p_0(n(0))$;
- the **medium entropy** $\displaystyle\Delta s_m = \sum_{\text{jumps } n \to m} \ln\frac{r(n, m)}{r(m, n)}$, which under local detailed balance is the heat dissipated divided by the temperature, in units $k_B = 1$;
- the **total entropy production** $\Delta s_{\mathrm{tot}} = \Delta s + \Delta s_m$.

The reversibility of the transition graph is what makes $\Delta s_m$ finite along a trajectory of $P$: every jump that occurs has a positive reverse rate, so each logarithm is finite. Together with $p_0(n(0)) > 0$ for $P$-almost every trajectory, this makes $\Delta s_{\mathrm{tot}}$ finite $P$-almost surely.

The **reversed process** runs the protocol backwards, $\tilde\lambda(\tau) = \lambda(t - \tau)$, started from the forward final law $p(\cdot, t)$. Its path law is carried to $\Omega$ by the time reflection $\tilde n(\tau) = n(t - \tau)$, and the resulting measure on $\Omega$ is written $\tilde P$.

## Depends on

None.

## Proof depends on

None.

## Sources

- U. Seifert, Entropy production along a stochastic trajectory and an integral fluctuation theorem, Phys. Rev. Lett. 95 (2005), 040602 (the system and medium entropies along a trajectory, and the master-equation setting). <https://arxiv.org/abs/cond-mat/0503686>
- Y. Murashita, K. Funo and M. Ueda, Nonequilibrium equalities in absolutely irreversible processes, Phys. Rev. E 90 (2014), 042110 (the reversed process with the reversed protocol started from the forward final law). <https://arxiv.org/abs/1401.4494>
