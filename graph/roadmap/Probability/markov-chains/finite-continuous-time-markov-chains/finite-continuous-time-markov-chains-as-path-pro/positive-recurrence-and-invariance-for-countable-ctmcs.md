# Invariant laws and positive recurrence for countable continuous-time chains

Let $Q=(q_{ij})$ be a stable conservative irreducible $Q$-matrix on a nonempty countable set $I$. Let $P(t)$ be the transition function of the [minimal chain](jump-and-holding-time-construction-for-minimal-ctmcs.md), assumed non-explosive from every state, and set $q_j=-q_{jj}$. For a probability vector $\pi$, the coordinate equations

$$\sum_{i\in I}\pi_iq_{ij}=0\quad(j\in I)$$

are equivalent to $\pi P(t)=\pi$ for all $t\ge0$. The coordinate equations include the finiteness of the incoming sum. Such a probability vector exists exactly when the chain is positive recurrent, and when it exists it is unique.

When $I$ has at least two states, irreducibility gives $q_j>0$ for all $j$. Let $m_j$ be the mean time, starting in $j$, to return to $j$ after the first departure, including the initial holding time. Positive recurrence means that these means are finite. In this case $\pi_j=1/(q_jm_j)$. The single absorbing state is the trivial positive recurrent case: the stationary law is the point mass, without using the return-time ratio.

The balance-to-stationarity implication does not require differentiating a countable sum. For fixed $j,t$, split the paths started with law $\pi$ by the number of jumps up to $t$. The zero-jump term in state $j$ is $\pi_j e^{-q_jt}$. With at most $n+1$ jumps, the last-jump term integrates the masses with at most $n$ jumps in states $i\ne j$ against $q_{ij}e^{-q_j(t-s)}\,ds$. Induction bounds those masses by $\pi_i$, and the balance equation makes the resulting upper bound for the total in $j$ equal to $\pi_j$. Non-explosion gives total mass one in the limit, so the coordinatewise bound is equality. Conversely, the same last-jump identity for a stationary law gives $\sum_{i\ne j}\pi_iq_{ij}=q_j\pi_j$. Norris's return-cycle theorem gives the equivalence between existence of a stationary probability law and finite mean return times in this irreducible non-explosive setting. The stationary law is unique and equals the normalized expected occupation measure of a return cycle. The mean time spent in $j$ during a cycle from $j$ is $1/q_j$, which gives the displayed ratio.

If positive weights $\theta_i$ satisfy detailed balance $\theta_iq_{ij}=\theta_jq_{ji}$ and $\sum_i\theta_i<\infty$, their normalization gives such a stationary law. For each $j$, the off-diagonal incoming sum is $\theta_j\sum_{i\ne j}q_{ji}=\theta_jq_j$, which is finite and cancels the diagonal term.

## Depends on

- [Minimal continuous-time Markov chain on a countable state space](jump-and-holding-time-construction-for-minimal-ctmcs.md)

## Proof depends on

- [Non-explosion criteria and Kolmogorov equations on a countable state space](non-explosion-criteria-and-kolmogorov-equations.md)

## Sources

- J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, §3.5 (invariant distributions and positive recurrence).
- K. Siegrist, *Probability, Mathematical Statistics, and Stochastic Processes*, §16.18, “Stationary and Limiting Distributions of Continuous-Time Chains” (the return-cycle occupation formula).
- M. Aldridge, [*Introduction to Markov Processes*, §20](https://mpaldridge.github.io/math2750/S20-long-term-jump.html), Theorems 20.1–20.2 (balance, stationary laws, and the single absorbing state).
