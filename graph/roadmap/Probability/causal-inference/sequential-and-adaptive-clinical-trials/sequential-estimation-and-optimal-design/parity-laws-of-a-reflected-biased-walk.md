# Parity laws of a reflected biased walk

Fix $1/2<p<1$, put $q=1-p$ and $r=q/p$, and let $P$ be the transition matrix on
$\{0,1,2,\ldots\}$ given by

$$
P(0,1)=1,\qquad P(k,k-1)=p,\qquad P(k,k+1)=q\quad(k\ge 1),
$$

with all other entries zero. The mean increment is $q-p<0$ at each positive state and $1$ at zero.
The chain is irreducible, has period two and is positive recurrent: starting at any state, the
mean time to return there after at least one step is finite. Its unique stationary probability is

$$
\pi(0)=\frac{1-r}{2},\qquad \pi(k)=\frac{1-r^2}{2}r^{k-1}\quad(k\ge 1).
$$

It satisfies detailed balance: $\pi(k)P(k,l)=\pi(l)P(l,k)$ for all states $k,l$.

For $i\in\{0,1\}$ let $C_i=\{2j+i:j\ge 0\}$, with $j$ integral. Each $C_i$ has $\pi$-mass
$1/2$. The two-step chain $P^2$ on $C_i$ is irreducible, aperiodic and positive recurrent, with
unique stationary probability $\pi_i(k)=2\pi(k)\mathbf 1_{\{k\in C_i\}}$. For every starting
state $x$ and $b\in\{0,1\}$, the law after $2m+b$ steps converges in total variation to the
stationary probability of the corresponding parity class:

$$
\lim_{m\to\infty}\frac12\sum_{k\ge 0}
\left|P^{2m+b}(x,k)-\pi_{(x+b)\bmod 2}(k)\right|=0.
$$

## Expansion

Separate the balance calculation at the reflecting boundary from the normalization of the two
parity laws. Establish the one-step identities $\pi_0P=\pi_1$ and $\pi_1P=\pi_0$ and the passage
from convergence on each class to convergence at odd times from an arbitrary starting state.

## Depends on

- [Markov chain with respect to a filtration](../../../markov-chains/chapman-kolmogorov-equations/is-markov-chain.md)
- [Recurrence of a Markov kernel](../../../markov-chains/foster-lyapunov-criteria/is-recurrent.md)

## Proof depends on

- [Normalized balance weights of a birth–death rate sequence](../../../markov-chains/birth-death-processes/birth-death-balance-weights.md)
- [Positive recurrence and stationary probability on a countable state space](../../../markov-chains/foster-lyapunov-criteria/stationary-probability-and-positive-recurrence.md)
- [Cyclic classes of a recurrent Markov chain](cyclic-classes-of-a-recurrent-markov-chain.md)
- [Convergence of an aperiodic countable Markov chain to stationarity](../../../markov-chains/foster-lyapunov-criteria/convergence-of-aperiodic-countable-markov-chains.md)
- [Chapman–Kolmogorov equations, forward form](../../../markov-chains/chapman-kolmogorov-equations/map-eq-bind-pow.md)

## Sources

- R. Durrett, [*Probability: Theory and Examples*](https://sites.math.duke.edu/~rtd/PTE/PTE5_011119.pdf), 5th ed., Cambridge University Press (2019), version 5 of January 11, 2019, §5.5, pp. 299–301, including (5.5.1) and Example 5.5.4, and pp. 306–307, and §5.6, pp. 312–314, for the conventions on birth–death transitions, detailed balance, positive recurrence, period and total variation. The result for this reflected walk is derived here.
