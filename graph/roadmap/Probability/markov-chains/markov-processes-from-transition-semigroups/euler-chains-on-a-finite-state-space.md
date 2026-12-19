# Euler chains on a finite state space

Let $E$ be a finite nonempty state space with the discrete topology, let $Q$ be a rate matrix on $E$ (nonnegative off-diagonal entries and all row sums zero), and let $a_N>0$ tend to $+\infty$. Then $P_N=I+Q/a_N$ is stochastic for all sufficiently large $N$. If $X^N$ is a chain with transition matrix $P_N$ and its initial law converges to $\mu$, the finite-dimensional laws of $t\mapsto X^N_{\lfloor a_Nt\rfloor}$ converge to those of the continuous-time chain with initial law $\mu$ and transition matrices $e^{tQ}$. The finitely many indices for which $P_N$ is not stochastic do not enter this limit.

The off-diagonal entries of $P_N$ are nonnegative, its row sums are one, and nonnegativity on the diagonal holds as soon as $a_N\ge\max_i(-q_{ii})$. The limit semigroup is Markov: choose $c>0$ at least $\max_i(-q_{ii})$ and put $R=I+Q/c$. Then $e^{tQ}=e^{-ct}\sum_{j\ge0}(ct)^jR^j/j!$, a probability-weighted sum of stochastic matrices. Its generator is $Q$ on all of $C(E,\mathbb R)$. Since $a_N(P_N-I)f=Qf$ for every test $f$, the [Trotter–Kurtz approximation criterion](trotter-kurtz-chain-semigroups-converge-to-a-lim.md) gives sup-norm convergence of the powers, uniformly for time in bounded intervals. The [finite-dimensional limit theorem](finite-dimensional-limits-from-semigroup.md) then applies, including when the first observation is at time zero.

## Depends on

- [Finite-dimensional limits from semigroups](finite-dimensional-limits-from-semigroup.md)

## Proof depends on

- [Trotter–Kurtz: chain semigroups converge to a limit semigroup](trotter-kurtz-chain-semigroups-converge-to-a-lim.md)

## Sources

- S. N. Ethier and T. G. Kurtz, [*Markov Processes: Characterization and Convergence*](https://doi.org/10.1002/9780470316658), Wiley, 1986, Chapter 1, §6, Theorem 6.5, pp. 31–32, and Chapter 4, §2, Theorem 2.6, pp. 168–169. Here the scaled difference operator is exactly $Q$, so no generator approximation error remains.
