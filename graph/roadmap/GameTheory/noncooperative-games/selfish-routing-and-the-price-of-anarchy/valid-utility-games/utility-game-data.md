# Utility game data

Fix a set $I$ of players and a common ground set $A$. A **utility game** specifies a finite
nonempty subset $S_i\subseteq A$ for each $i\in I$. Its underlying [strategic game](../../../not-yet-classified/part-02/strategic-game/strategic-game.md)
has those action sets and a real payoff $u_i(s)$ for each player at each [pure profile](profile.md)
$s$, where a profile chooses one member of $S_i$ for every $i$. The utility game also specifies
a real-valued social value $V$ on the finite subsets of $A$.

The ground set may contain elements that no player can choose, and the player set and
ambient ground set need not be finite. Validity and basicness are not part of these data.

## Related topics

- [Available actions of a utility game](available-actions.md)
- [Valid utility games on available actions](valid-and-basic-utility-games.md)

## Sources

- É. Tardos and T. Wexler, [Network Formation Games and the Potential Function Method](https://www.cs.cornell.edu/~eva/agtchap19.pdf), in *Algorithmic Game Theory*, Cambridge University Press, 2007, §19.4.3, p. 502, the data preceding properties (i)–(iii). The source takes the ground set to be the union of the action sets.
