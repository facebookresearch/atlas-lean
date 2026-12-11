# Predicates

The predicates of a utility game $G$ with finitely many players: three propositions, validity, basicness and monotonicity, each with an equivalence to its defining condition. Each player chooses one element of its own nonempty finite action set; at a pure profile $s$, write $X$ for the set of elements chosen, $X_{-i}$ for the set chosen by the players other than $i$ (an element chosen by two players stays in $X_{-i}$), $u_i(s)$ for player $i$'s real payoff and $V$ for the social value of $G$ on finite subsets of the ground set. Validity holds if and only if, for all finite sets $B \subseteq C$ of the ground set and every element $x \notin C$ of the ground set, whether or not some player can choose them, the change in $V$ from adding $x$ to $C$ is at most the change from adding $x$ to $B$, and at every profile $\sum_i u_i(s) \le V(X)$ and $u_i(s) \ge V(X) - V(X_{-i})$ for every player $i$. Basicness holds if and only if the game is valid and $u_i(s) = V(X) - V(X_{-i})$ at every profile for every player. Monotonicity holds if and only if $V(B) \le V(C)$ for all finite sets $B \subseteq C$ of the ground set.

## Sources

- É. Tardos and T. Wexler, [Network Formation Games and the Potential Function Method](https://www.cs.cornell.edu/~eva/agtchap19.pdf), §19.4.3, p. 502 of the authors' chapter (utility games on the union of the action sets).
