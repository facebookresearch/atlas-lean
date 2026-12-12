# McLennan's beneficial strategic aggregation

In any finite common-interest voting game, a strategy profile maximizing the common expected payoff is a Bayesian Nash equilibrium, so whenever sincere voting aggregates information well, some equilibrium does at least as well.

**Setting.** Finitely many voters $i=1,\dots,n$, a finite state space $\Omega$ with prior $\mu$, finite signal sets $S_i$ with a joint law $P(s\mid\omega)$, finite nonempty vote sets $V_i$, a voting rule $\phi:\prod_i V_i\to\Delta(X)$ into lotteries over a finite outcome set $X$, and a common utility $u:X\times\Omega\to\mathbb{R}$. A mixed strategy for $i$ is a map $\sigma_i:S_i\to\Delta(V_i)$ and the common expected payoff is $U(\sigma)=\mathbb{E}[u(\phi(v),\omega)]$.

**Theorem (McLennan 1998).** The function $U$ attains its maximum on the compact set of mixed strategy profiles, and every maximizer $\sigma^*$ is a Bayesian Nash equilibrium. Consequently, for every profile $\sigma$, in particular sincere voting,

$$
\max_{\tau\ \text{equilibrium}} U(\tau)\ \ge\ U(\sigma).
$$

**Consequence.** In Condorcet jury settings where sincere majority voting selects the correct alternative with probability tending to $1$ as $n\to\infty$, there are Nash equilibria whose probability of a correct decision also tends to $1$.

**Proof.** $U$ is multilinear, hence continuous, on a product of simplices, so a maximizer exists. Since all voters share $U$, a profitable unilateral deviation from $\sigma^*$ would raise $U$, contradicting maximality.

## Depends on

None.

## Proof depends on

None.

## Sources

- McLennan, A. (1998). [Consequences of the Condorcet Jury Theorem for Beneficial Information Aggregation by Rational Agents](https://doi.org/10.2307/2585673). American Political Science Review 92, 413-418.
