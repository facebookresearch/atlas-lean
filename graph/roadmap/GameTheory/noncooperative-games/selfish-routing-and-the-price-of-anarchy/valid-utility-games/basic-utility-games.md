# Basic utility games

Let $G$ be a [utility game](utility-game-data.md) with finitely many players and decidable
equality on players and ground elements. The game is **basic** if it is [valid on available
actions](valid-and-basic-utility-games.md) and at every pure profile $s$ each player $i$ receives
exactly its [marginal contribution](marginal-value-2.md):

$$
u_i(s)=V(X(s))-V(X_{-i}(s)).
$$

Here $X(s)$ is the set of all chosen elements and $X_{-i}(s)$ the set chosen by players other
than $i$. If another player chose $i$'s element, it remains in $X_{-i}(s)$. Equality does
not replace the other validity conditions. Basicness does not require monotonicity.

## Sources

- É. Tardos and T. Wexler, [Network Formation Games and the Potential Function Method](https://www.cs.cornell.edu/~eva/agtchap19.pdf), in *Algorithmic Game Theory*, Cambridge University Press, 2007, §19.4.3, p. 502, basicness as equality in condition (iii) of a utility game.
