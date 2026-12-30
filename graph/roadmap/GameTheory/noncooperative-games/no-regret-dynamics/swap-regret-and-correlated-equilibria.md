# Swap regret and correlated equilibria

Which distribution does a swap-regret bound describe? Consider a finite game with nonempty
finite action sets $S_i$, real costs $c_i$ and payoffs $u_i=-c_i$. At profile $s$, player $i$
can replace the recommended action $s_i$ by $\phi(s_i)$ for a map $\phi:S_i\to S_i$. With the
other actions $s_{-i}$ unchanged, the gain is $g_i^\phi(s)=u_i(\phi(s_i),s_{-i})-u_i(s)$.
For $\varepsilon\in\mathbb{R}$, a swap $\varepsilon$-correlated equilibrium is a probability distribution
$\sigma$ on profiles with $\mathbb{E}_{s\sim\sigma}g_i^\phi(s)\le\varepsilon$ for every player
and every remapping. The expectation is unconditional. With no players the inequalities are
vacuous; otherwise the identity map rules out negative error.

For $T\ge 1$ rounds, use player $i$'s action probabilities $p_t$ and loss vectors $\ell_t$ to
measure average swap regret. The same map must be used in every round:

$$\max_{\phi:S_i\to S_i}\frac1T\sum_{t=1}^T\sum_{a\in S_i}p_t(a)\bigl(\ell_t(a)-\ell_t(\phi(a))\bigr).$$

If this quantity is at most $\varepsilon$ for every player, the two cases give the following
swap $\varepsilon$-correlated equilibria:

- **Realized play.** For profiles $s^1,\ldots,s^T$, take $p_t$ concentrated on $s_i^t$ and
  $\ell_t(a)=c_i(a,s_{-i}^t)$. The regret is $\max_\phi T^{-1}\sum_t g_i^\phi(s^t)$ and
  the [resulting law](../regret-and-empirical-equilibria/is-switching-correlated-eq-empirical-iff.md) is the empirical distribution.
- **Mixed play.** In round $t$ the players randomize independently with distributions $p_j^t$.
  Take $p_t=p_i^t$ and let $\ell_t(a)$ be the expected cost of $a$ against the other players'
  mixed strategies. The [resulting law](../regret-and-empirical-equilibria/is-switching-correlated-eq-expect-produc.md) is the average of the round-by-round products,
  $\sigma(s)=T^{-1}\sum_t\prod_j p_j^t(s_j)$.

A map changing just one recommendation gives the [one-switch bound](../regret-and-empirical-equilibria/is-correlated-eq-of-is-switching-correla.md)
with the same error. The two tests [agree at zero error](../selfish-routing-and-the-price-of-anarchy/is-switching-correlated-eq-zero-iff.md).
For positive error the converse can fail: the [gains on distinct recommendations add](../regret-and-empirical-equilibria/sum-mul-map-gain.md)
under a single map. A [conditional gain](../regret-and-empirical-equilibria/cond-gain.md) instead
divides the one-switch gain by the probability of the recommendation when this is positive.

## Depends on

- [Expected loss](external-and-swap-regret/expected-loss.md)
- [Swap regret](external-and-swap-regret/swap-regret.md)
- [Point masses at the realized actions](../regret-and-empirical-equilibria/dirac-play.md)
- [Losses against realized play](../regret-and-empirical-equilibria/induced-loss.md)
- [Losses against mixed strategies](../regret-and-empirical-equilibria/mixed-loss.md)
- [Empirical distribution of play](empirical.md)
- [Product distribution of mixed strategies](../correlated-equilibria/product-dist.md)
- [Gain from a remapping](../regret-and-empirical-equilibria/map-gain.md)
- [Correlated equilibrium for all remappings](../selfish-routing-and-the-price-of-anarchy/is-switching-correlated-eq.md)
- [Gain from a switched recommendation](../correlated-equilibria/switch-gain.md)
- [Correlated equilibrium](../correlated-equilibria/is-correlated-eq.md)

## Proof depends on

- [Swap regret of a realized history](../regret-and-empirical-equilibria/swap-regret-dirac-play-eq-sup.md)
- [Swap regret and the empirical distribution](../regret-and-empirical-equilibria/is-switching-correlated-eq-empirical-iff.md)
- [Swap regret and the average of product distributions](../regret-and-empirical-equilibria/is-switching-correlated-eq-expect-produc.md)
- [All-map to one-switch, at the same error](../regret-and-empirical-equilibria/is-correlated-eq-of-is-switching-correla.md)
- [All-map gains of a distribution](../regret-and-empirical-equilibria/sum-mul-map-gain.md)
- [Remappings and single switches at zero error](../selfish-routing-and-the-price-of-anarchy/is-switching-correlated-eq-zero-iff.md)

## Related topics

- [No conditional regret characterises correlated equilibria](../correlated-equilibria/is-correlated-eq-empirical-iff.md): the one-switch test on realized play.

## Sources

- [Separation at $\varepsilon=1/2$ in the two-round matching game](https://github.com/facebookresearch/atlas-lean/blob/7fcd8a7a14fb9b5ede4a08bb1d3ae012672cf4dc/library/tests/MathlibExtTest/GameTheory/EmpiricalDeviations.lean#L128-L186)
- Source: [Tim Roughgarden, *From External Regret to Swap Regret and the Minimax Theorem*, CS364A Lecture 18, Stanford University, 2013 (Definition 1.2 and Proposition 1.3)][roughgarden2013swap] (not read; unverified)
- Source: [S. Hart and A. Mas-Colell, *A Simple Adaptive Procedure Leading to Correlated Equilibrium*, Econometrica, 2000 (§2, correlated equilibrium inequalities)][hartmascolell2000adaptive] (not read; unverified)

[roughgarden2013swap]: http://theory.stanford.edu/~tim/f13/l/l18.pdf
[hartmascolell2000adaptive]: http://ma.huji.ac.il/hart/papers/adapt0.pdf
