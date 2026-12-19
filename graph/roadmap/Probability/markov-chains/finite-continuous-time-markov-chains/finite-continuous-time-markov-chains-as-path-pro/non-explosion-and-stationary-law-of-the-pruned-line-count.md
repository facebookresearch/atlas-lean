# Non-explosion and stationarity of the pruned lookdown line count

Let $\sigma>0$, $\theta\ge 0$ and $\nu_0+\nu_1=1$ with $\nu_0,\nu_1\ge 0$. Consider the minimal continuous-time chain on $\mathbb N_0$ with [generator $Q$ of the pruned lookdown ancestral selection graph line count](pruned-lookdown-asg-line-counting-generator-froz.md). From $0$ it jumps to $1$ at rate $\sigma$. For $n\ge 1$, the upward rate is $q(n,n+1)=(n+1)\sigma$, the downward unit-jump rate is $q(n,n-1)=n(n+1)+n\theta\nu_1+\theta\nu_0$, and $q(n,n-\ell)=\theta\nu_0$ for $2\le\ell\le n$. All other off-diagonal rates vanish.

**Proposition.** This chain is non-explosive from every state, irreducible and positive recurrent. Its unique stationary law $\rho=(\rho_n)_{n\ge 0}$ is the unique probability vector satisfying $\rho Q=0$.

## Depends on

- [Generator of the pruned lookdown ancestral selection graph line count](pruned-lookdown-asg-line-counting-generator-froz.md)
- [Minimal continuous-time Markov chain on a countable state space](jump-and-holding-time-construction-for-minimal-ctmcs.md)
- [Invariant laws and positive recurrence for countable continuous-time chains](positive-recurrence-and-invariance-for-countable-ctmcs.md)

## Proof depends on

- [Non-explosion criteria and Kolmogorov equations on a countable state space](non-explosion-criteria-and-kolmogorov-equations.md)
- [Foster–Lyapunov criteria for stationary distributions of continuous-time Markov chains](../../../../Biology/systems-biology/stochastic-reaction-networks-and-simulation/stochastic-reaction-networks/stochastic-complex-balance-and-deficiency-zero/stationary-distributions-of-stochastic-reaction-networks/foster-lyapunov-criteria-for-continuous-time-markov-chains.md), for the existence of a stationary law.
- [Normalized balance weights of a birth–death rate sequence](../../birth-death-processes/birth-death-balance-weights.md), for the birth–death special case.

## Expansion

- **Non-explosion and irreducibility.** For $V(n)=n+1$ only the upward jump contributes positively to $QV$. Thus $QV(n)\le\sigma V(n)$, including at $n=0$. The finite sublevel sets of $V$ give non-explosion. The neighboring upward rates are positive and $q(n,n-1)\ge n(n+1)>0$ for $n\ge1$, so neighboring jumps connect any two states.
- **Stationarity.** Take $v(n)=n+1$, which is at least $1$ and has finite sublevel sets. At $n=0$, $Qv(0)=\sigma$. For $n\ge1$, only the upward jump raises $v$, by one at rate $(n+1)\sigma$, and every downward jump lowers it, so $Qv(n)\le (n+1)\sigma-\bigl(n(n+1)+n\theta\nu_1+\theta\nu_0\bigr)\le (n+1)\sigma-n(n+1)$. Hence $Qv(n)\le -v(n)+(n+1)(\sigma+1-n)$ for every $n\ge0$, with equality at $n=0$. The constant $d_2=\sup_{n\ge0}(n+1)(\sigma+1-n)$ is finite, because $(n+1)(\sigma+1-n)<0$ for $n>\sigma+1$, and $Qv\le -v+d_2$. Criterion 3 of the [Foster–Lyapunov criteria](../../../../Biology/systems-biology/stochastic-reaction-networks-and-simulation/stochastic-reaction-networks/stochastic-complex-balance-and-deficiency-zero/stationary-distributions-of-stochastic-reaction-networks/foster-lyapunov-criteria-for-continuous-time-markov-chains.md), with $d_1=1$, shows that the chain is regular, bounded in probability and converges to a stationary limit law, so a stationary law exists. The chain is irreducible, so [invariant laws and positive recurrence](positive-recurrence-and-invariance-for-countable-ctmcs.md) turns this law into a probability vector $\rho$ with $\rho Q=0$ and gives positive recurrence and uniqueness. The manuscript counts levels starting at one, hence its count $L_0=n+1$ corresponds to state $n$ here. Equations (10)–(11) give $\rho_n=\mathbb P(L_0=n+1)$ and the balance equation in these shifted states, for source states $k\ge2$; the source's downward rate at $k=1$ is not a transition of this chain.
- **Special cases.** When $\theta\nu_0=0$, the chain has only neighboring jumps, and its stationary law is given by normalized birth–death balance weights. When $\sigma=0$ (outside the proposition), state $0$ is absorbing and reachable from every other state, so the unique stationary law is $\delta_0$ but the chain is not irreducible.

## Sources

- U. Lenz, S. Kluth, E. Baake and A. Wakolbinger, [*Looking down in the ancestral selection graph: a probabilistic approach to the common ancestor type distribution*](https://doi.org/10.1016/j.tpb.2015.01.005), *Theoretical Population Biology* 103 (2015), 27–37. [Author manuscript](https://arxiv.org/abs/1409.0642v2), §5.2, Eq. (9) for the one-based rates, and Eqs. (10)–(11) for the stationary law and its balance equation. Remark 3 there obtains the stationary law from a time-stationary pruning construction; this page shows its existence with a Foster–Lyapunov function instead.
