# Minus-infinity values in weighted timed games

A value of $-\infty$ is not the payoff for playing forever: in a weighted timed reachability game, a play that never reaches a target costs Min $+\infty$. The value asks how low Min can make the worst-case payoff. A reset loop controlled by Min and a target with final weight $-\infty$ give two distinct examples.

- [The minus-infinity value problem](minus-infinity-value-problem.md)
- [A one-clock reset loop of value minus infinity](one-clock-reset-loop.md)
- [Almost-divergent weighted timed games](almost-divergent-games.md)
- [Timed reachability as a minus-infinity value problem](timed-reachability-reduction.md)

## The strict-threshold construction

Busatto-Gaston, Monmege and Reynier state in Proposition 3.12 that the minus-infinity value problem is undecidable for general weighted timed games. Their construction starts with a game with zero final weights, one target $\ell_t$, an initial location $\ell_0$ with all clocks zero, and a nonnegative integer $\alpha$. The [strict reachability objective](../priced-timed-games-with-constrained-price-bounde.md) asks whether Min has one strategy under which every play reaches $\ell_t$ with accumulated weight strictly less than $\alpha$. The authors cite the [undecidability of constrained-price reachability with arbitrary prices](../winning-priced-timed-games-with-negative-prices.md) for the strict comparison; the nonnegative-price result they cite uses the non-strict comparison.

In their construction $\ell_t$ becomes a Min location with two choices: return to $\ell_0$ by an unguarded edge of discrete weight $-\alpha$ that resets every clock, or exit by an edge of discrete weight zero to a fresh Min target. The construction uses no nonzero final weight. The authors claim that the new game has value $-\infty$ at $(\ell_0,\mathbf 0)$ exactly when Min can guarantee the strict reachability objective in the original game.

## The almost-divergent case

For almost-divergent games, Proposition 3.11 gives an EXPTIME-completeness result for the same question at the all-zero valuation. Its hardness construction assigns final weight $-\infty$ to the targets of a timed reachability game. For the upper bound, Section 5 identifies configurations of infinite value before the other values are approximated.

## Sources

- D. Busatto-Gaston, B. Monmege and P.-A. Reynier, [“Optimal controller synthesis for timed systems”](https://arxiv.org/pdf/2104.12577v5), *Logical Methods in Computer Science* 19(1):20 (2023), §2.4, Example 2.10, Definition 3.6, Propositions 3.11–3.12 and §5. DOI: 10.46298/lmcs-19(1:20)2023.
- T. Brihaye, G. Geeraerts, S. N. Krishna, L. Manasa, B. Monmege and A. Trivedi, “Adding negative prices to priced timed games”, *CONCUR 2014*, pp. 560–575, [§3, Theorem 2(1)](https://arxiv.org/pdf/1404.5894v6).
