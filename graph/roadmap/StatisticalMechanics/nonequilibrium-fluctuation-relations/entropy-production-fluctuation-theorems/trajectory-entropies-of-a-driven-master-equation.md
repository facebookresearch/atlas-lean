# Trajectory entropies of a driven master equation

Fix a finite state space and time-dependent rates $r_{\lambda(\tau)}(n, m)$ for $0 \le \tau \le t$, each $r_\lambda$ a [rate matrix](../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md), with $\tau \mapsto r_{\lambda(\tau)}$ continuous on $[0, t]$, and a reversible transition graph: $r_\lambda(m, n) > 0$ whenever $r_\lambda(n, m) > 0$. Let $p(n, \tau)$ be the [forward Kolmogorov flow](../../../Probability/markov-chains/finite-continuous-time-markov-chains/forward-kolmogorov-flows-of-time-dependent-rate/is-forward-flow.md) from an initial law $p_0$ (unique, by [uniqueness of forward flows](../../../Probability/markov-chains/finite-continuous-time-markov-chains/forward-kolmogorov-flows-of-time-dependent-rate/forward-flow-unique.md)), and let $\Omega$ be the space of right-continuous step trajectories $n(\tau)$ on $[0, t]$, with the jump times $0 < \tau_1 < \cdots < \tau_N \le t$ and the jump $\sigma$-algebra of the [time-dependent path law](../../../Probability/markov-chains/finite-continuous-time-markov-chains/forward-kolmogorov-flows-of-time-dependent-rate/time-dependent-ctmc-path-law.md), carrying the forward path law $P$ from $p_0$.

Along a trajectory, the three entropies are

- the **system entropy change** $\Delta s = -\ln p(n(t), t) + \ln p_0(n(0))$;
- the **medium entropy** $\displaystyle\Delta s_m = \sum_{j=1}^{N} \ln\frac{r_{\lambda(\tau_j)}(n_{j-1}, n_j)}{r_{\lambda(\tau_j)}(n_j, n_{j-1})}$, each rate taken at the protocol value at its own jump time, with $n_{j-1} \to n_j$ the $j$-th jump;
- the **total entropy production** $\Delta s_{\mathrm{tot}} = \Delta s + \Delta s_m$.

$\Delta s_{\mathrm{tot}}$ is defined on the set where all three terms are finite, which the hypotheses make a set of full $P$-measure: reversibility gives every jump that occurs a positive reverse rate, so each logarithm in $\Delta s_m$ is finite; continuity of the rates on the compact $[0, t]$ bounds the escape rates, so $P$ is a probability measure on $\Omega$ with no explosion and the sum over jumps is a finite sum; and $p_0(n(0)) > 0$ and $p(n(t), t) > 0$ hold almost surely because the one-time marginals of $P$ are the forward flow.

The **reversed process** runs the protocol backwards, $\tilde\lambda(\tau) = \lambda(t - \tau)$, started from the forward final law $p(\cdot, t)$. Its path law is carried to $\Omega$ by the time reflection $\tilde n(\tau) = n(t - \tau)$, taken in its right-continuous version, and the resulting measure on $\Omega$ is written $\tilde P$.

## Depends on

- [Rate matrix](../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Forward Kolmogorov flow](../../../Probability/markov-chains/finite-continuous-time-markov-chains/forward-kolmogorov-flows-of-time-dependent-rate/is-forward-flow.md)
- [Path law of a finite continuous-time Markov chain with time-dependent rates](../../../Probability/markov-chains/finite-continuous-time-markov-chains/forward-kolmogorov-flows-of-time-dependent-rate/time-dependent-ctmc-path-law.md)
- [Existence of forward flows](../../../Probability/markov-chains/finite-continuous-time-markov-chains/forward-kolmogorov-flows-of-time-dependent-rate/exists-is-forward-flow.md)
- [Uniqueness of forward flows](../../../Probability/markov-chains/finite-continuous-time-markov-chains/forward-kolmogorov-flows-of-time-dependent-rate/forward-flow-unique.md)
- [One-time marginals of a time-dependent chain are the forward flow](../../../Probability/markov-chains/finite-continuous-time-markov-chains/forward-kolmogorov-flows-of-time-dependent-rate/time-dependent-marginals-are-forward-flow.md)

## Proof depends on

None.

## Sources

- U. Seifert, Entropy production along a stochastic trajectory and an integral fluctuation theorem, Phys. Rev. Lett. 95 (2005), 040602 (the system and medium entropies along a trajectory, and the master-equation setting). <https://arxiv.org/abs/cond-mat/0503686>
- Y. Murashita, K. Funo and M. Ueda, Nonequilibrium equalities in absolutely irreversible processes, Phys. Rev. E 90 (2014), 042110 (the reversed process with the reversed protocol started from the forward final law). <https://arxiv.org/abs/1401.4494>
