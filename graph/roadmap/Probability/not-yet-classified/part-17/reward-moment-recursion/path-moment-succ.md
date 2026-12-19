# Moment recursion for a Markov chain with transition rewards

Let $S$ be a finite set of
states, let $P$ be a real matrix on $S$ with nonnegative entries, whose entry $P(s', s)$ is the
weight of a move from $s$ to $s'$, and let $q(s', s)$ be probability measures on $\mathbb R$, the
laws of the rewards of the moves, under which every power $r^k$ of the reward is integrable. Write
$R_k$ for the matrix of $k$-th reward moments, $R_k(s', s) = \int r^k \, dq(s', s)(r)$, and
$\rho_k(n)$ for the vector whose entry at $s$ is the integral of $(r_0 + \dots + r_{n-1})^k$, the
$k$-th power of the total reward of the first $n$ moves, against the finite-horizon path measure
of the chain started at $s$. That measure lives on the states $x_0, \dots, x_n$ and the rewards
$r_0, \dots, r_{n-1}$: for $n = 0$ it is the point mass at the path that consists of $s$ alone,
and for $n + 1$ it is the sum over $s'$ of $P(s', s)$ times the image of the product of $q(s', s)$
(the first reward) and the path measure of horizon $n$ from $s'$ (the rest of the path) under
putting $s$ in front of the states and the first reward in front of the rewards. Then for every
order $k$ and horizon $n$,

$$\rho_k(n + 1) = \sum_{j=0}^{k} \binom{k}{j} (P \circ R_{k-j})^{\mathsf T} \rho_j(n),$$

where $\circ$ is the entrywise product.

## Sources

- H. Caswell, "Beyond R0: demographic models for variability of lifetime reproductive output", PLoS ONE 6(6) (2011), e20809, section "Analysis", Proposition 1, Eq. (13), which is stated there for the column-stochastic matrix of an absorbing chain whose absorbing state pays nothing, with $n = 0, \dots, T - 1$ steps remaining before a terminal time $T$; the statement for any matrix with nonnegative entries and every horizon is derived here.
