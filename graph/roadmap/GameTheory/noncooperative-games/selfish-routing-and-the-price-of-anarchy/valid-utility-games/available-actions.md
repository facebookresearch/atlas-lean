# Available actions of a utility game

For a [utility game](utility-game-data.md) on ground set $A$, write $S_i$ for the action set
of player $i$. The **available elements** are those $a\in A$ for which there exists a player
$i$ with $a\in S_i$. Thus the available elements form $U=\bigcup_i S_i$. An element is listed
once even if several players can choose it. It need not be chosen at the current profile.
If there are no players, $U$ is empty.

## Related topics

- [Social value on available actions](social-value-on-available-actions.md)

## Sources

- É. Tardos and T. Wexler, [Network Formation Games and the Potential Function Method](https://www.cs.cornell.edu/~eva/agtchap19.pdf), in *Algorithmic Game Theory*, Cambridge University Press, 2007, §19.4.3, p. 502, the union of the individual strategy sets.
