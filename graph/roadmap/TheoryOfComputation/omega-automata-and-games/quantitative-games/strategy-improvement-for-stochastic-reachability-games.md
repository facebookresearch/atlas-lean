# Strategy improvement for stochastic reachability games

Let $\mathcal{G}$ be a [stochastic reachability game](stochastic-arenas-and-games.md) whose transition probabilities are rational, with $D$
a common denominator of all of them and $K$ the number of random vertices $u$ with $\delta(u)(v) > 0$ for at least two different $v$. For a pure
positional strategy $\sigma$ of Max, let $\mathrm{val}^\sigma(u)$ be the infimum, over strategies $\tau$ of Min, of the probability of
reaching $\mathrm{Win}$ from $u$ when Max plays $\sigma$ and Min plays $\tau$. An edge $u \to v$ with $u$ a vertex of Max is *improving* for
$\sigma$ if $\mathrm{val}^\sigma(v) > \mathrm{val}^\sigma(u)$. For a set $S$ of improving edges containing at most one outgoing edge of each
vertex of Max, $\sigma[S]$ is the pure positional strategy that plays the edge of $S$ at each vertex of Max having one and agrees with
$\sigma$ at every other vertex of Max. Then:

1. **Progress.** If $S$ is non-empty, then $\mathrm{val}^\sigma(u) \le \mathrm{val}^{\sigma[S]}(u)$ for every vertex $u$, with strict
   inequality for at least one vertex.
2. **Optimality.** If $\sigma$ has no improving edge, then $\sigma$ is optimal: $\mathrm{val}^\sigma = \mathrm{val}^{\mathcal{G}}$.
3. **Termination.** The strategy improvement algorithm starts from any pure positional strategy $\sigma_0$ of Max and, while $\sigma_i$ has an
   improving edge, sets $\sigma_{i+1} = \sigma_i[S_i]$ for an arbitrary non-empty set $S_i$ of improving edges as above. Whatever the
   choices, it stops after at most $\lvert V_{\mathrm{Max}} \rvert \cdot D^K$ iterations, and the strategy it returns is optimal.

Each $\mathrm{val}^\sigma$ is the solution of a linear program and can be computed in polynomial time.

## Depends on

- [Stochastic arenas, stochastic reachability games and simple stochastic games](stochastic-arenas-and-games.md)

## Proof depends on

- [Stochastic reachability games are positionally determined](stochastic-reachability-games-are-positionally-determined.md)
- [Values of stochastic reachability games are rationals with small denominators](stochastic-reachability-game-values-are-rationals-with-small-denominators.md)

## Sources

- N. Fijalkow (ed.), *Games on Graphs: From Logic and Automata to Algorithms*, Cambridge University Press, 2026, doi:10.1017/9781009500678 (numbering of the version arXiv:2305.10546v2, 2025), Chapter 7 (N. Bertrand, P. Bouyer, N. Fijalkow and M. Skomra, "Stochastic games"): Section 7.4, the definitions of improving edges and of $\sigma[S]$, Algorithm 7.3, Lemma 7.11 (the linear program for $\mathrm{val}^\sigma$, computable in polynomial time), Theorem 7.11 (progress), Theorem 7.12 (optimality) and Theorem 7.14 (at most $\lvert V_{\mathrm{Max}} \rvert \cdot D^K$ iterations), with their proofs; Section 7.1, the definition of values ($\mathrm{val}^\sigma(u) = \inf_\tau \mathbb{P}^u_{\sigma,\tau}(\mathrm{Reach}(\mathrm{Win}))$ is the value of $\sigma$ used there).
