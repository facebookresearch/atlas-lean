# Ben-Porath common certainty of rationality in perfect-information games

In generic perfect-information games, common certainty of rationality at the start of play implies only the outcomes of one round of weak dominance followed by iterated strict dominance, which can differ from backward induction.

**Setting.** A finite game of perfect information, generic in that no player is indifferent between distinct terminal nodes. Let $S^\infty W$ be the strategy profiles obtained by deleting all weakly dominated strategies once and then iteratively deleting strictly dominated strategies. Players hold beliefs over opponents' strategies and beliefs that are updated by Bayes rule where possible; rationality means sequential optimality given these beliefs. Common certainty of rationality means common belief with probability one, at the root of the tree, that all players are rational.

**Theorem (Ben-Porath 1997).** The set of terminal outcomes consistent with rationality and common certainty of rationality at the root equals the set of outcomes induced by profiles in $S^\infty W$:

$$
\{z(s):s\ \text{consistent with common certainty of rationality}\}=\{z(s):s\in S^\infty W\}.
$$

This set always contains the backward induction outcome and may be strictly larger.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Sequential rationality at unreached nodes rules out exactly the weakly dominated strategies once, because players assign positive probability to every reachable node at the root.
- Certainty of rationality is only imposed at the root, so after a surprise players may revise beliefs freely; further reasoning reduces to iterated strict dominance on reduced strategies.
- Genericity ensures that outcome sets are determined by these deletion steps, and examples such as centipede-like games show the inclusion of non-backward-induction outcomes.

## Sources

- Ben-Porath, E. (1997). Rationality, Nash equilibrium and backwards induction in perfect-information games. Review of Economic Studies 64, 23-46. [doi:10.2307/2971739](https://doi.org/10.2307/2971739)
