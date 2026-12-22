# Monotone utility games

Let $G$ be a [utility game](utility-game-data.md) and $U$ its set of [available elements](available-actions.md).
The game is **monotone** if its [social value on available actions](social-value-on-available-actions.md)
is nondecreasing under inclusion. In other words, for all finite subsets $B\subseteq C\subseteq U$,
$V(B)\leq V(C)$. This includes the empty set and is not restricted to profiles. It imposes
no condition on sets containing unavailable elements or on individual payoffs, and it does
not require finitely many players.

## Related topics

- [Valid utility games on available actions](valid-and-basic-utility-games.md)
- [Utility-game predicates on the whole ambient ground set](utility-game-predicates.md)

## Sources

- É. Tardos and T. Wexler, [Network Formation Games and the Potential Function Method](https://www.cs.cornell.edu/~eva/agtchap19.pdf), in *Algorithmic Game Theory*, Cambridge University Press, 2007, §19.4.3, p. 502, monotonicity on the union of strategy sets.
