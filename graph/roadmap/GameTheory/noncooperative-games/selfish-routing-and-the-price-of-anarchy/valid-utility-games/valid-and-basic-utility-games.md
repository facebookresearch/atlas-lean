# Valid utility games on available actions

Let $G$ be a [utility game](utility-game-data.md) with a finite set $I$ of players and
decidable equality on players and ground elements. Write $S_i$ for player $i$'s action set,
$U=\bigcup_{i\in I}S_i$ for the [available elements](available-actions.md), and $V$ for
social value. At a pure profile $s$, write $X(s)=\{s_j:j\in I\}$ for the set of chosen elements,
$X_{-i}(s)=\{s_j:j\in I,\ j\ne i\}$ for the set chosen by the other players, and $u_i(s)$
for player $i$'s payoff. Omitting $i$ leaves its element in $X_{-i}(s)$ if another player also
chose it. The [marginal contribution](marginal-value-2.md) is $V(X(s))-V(X_{-i}(s))$.

The game is **valid** if all three conditions hold:

1. The [social value restricted to available elements](social-value-on-available-actions.md)
   has diminishing returns: for finite $B\subseteq C\subseteq U$ and any $a\in U\setminus C$,
   $V(C\cup\{a\})-V(C)\leq V(B\cup\{a\})-V(B)$.
2. At every profile $s$, $\sum_{i\in I}u_i(s)\leq V(X(s))$.
3. At every profile $s$ and for every $i\in I$, $V(X(s))-V(X_{-i}(s))\leq u_i(s)$.

The set-function condition is not restricted to sets realized by profiles, but it does
not test unavailable elements. No monotonicity, payoff sign, or normalization is assumed.

## Related topics

- [Submodular set function](../../../../ComputerScience/algorithm-design-and-optimization/approximation-algorithms/maximum-n-times-coverage/is-submodular.md)
- [Basic utility games](basic-utility-games.md)
- [Monotone utility games](monotone-utility-games.md)
- [Utility-game predicates on the whole ambient ground set](utility-game-predicates.md)

## Sources

- É. Tardos and T. Wexler, [Network Formation Games and the Potential Function Method](https://www.cs.cornell.edu/~eva/agtchap19.pdf), in *Algorithmic Game Theory*, Cambridge University Press, 2007, §19.4.3, p. 502, conditions (i)–(iii) on the union of action sets.
