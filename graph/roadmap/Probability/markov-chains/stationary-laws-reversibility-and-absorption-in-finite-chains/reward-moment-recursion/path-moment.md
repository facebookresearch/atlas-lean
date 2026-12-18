# Moments of the total reward of a Markov chain over a finite horizon

Let $S$ be a finite
set of states, let $P$ be a real matrix on $S$, whose entry $P(s', s)$ is the weight of a move from
$s$ to $s'$ and is read as $0$ where it is negative, and let $q(s', s)$ be measures on
$\mathbb R$, the measures of the rewards of the moves. For an order $k$, a horizon $n$ and a
starting state $s$, the moment of order $k$ of the total reward over $n$ moves from $s$ is the
integral of $(r_0 + \dots + r_{n-1})^k$, the $k$-th power of the total reward of the first $n$
moves, against the finite-horizon path measure of the chain started at $s$. That measure lives on
the states $x_0, \dots, x_n$ and the rewards $r_0, \dots, r_{n-1}$: for $n = 0$ it is the point
mass at the path that consists of $s$ alone, and for $n + 1$ it is the sum over $s'$ of $P(s', s)$
times the image of the product of $q(s', s)$ (the first reward) and the path measure of horizon $n$
from $s'$ (the rest of the path) under putting $s$ in front of the states and the first reward in
front of the rewards.

## Sources

- H. Caswell, "Beyond R0: demographic models for variability of lifetime reproductive output", PLoS ONE 6(6) (2011), e20809, section "Analysis", Eqs. (4)–(9), the moments of the reward still to be accumulated with $n$ steps remaining before a terminal time, which are defined there for an absorbing chain whose absorbing state pays nothing; the form for any real matrix and any reward measures is introduced here.
