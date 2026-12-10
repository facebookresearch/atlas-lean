# Valid, basic, and monotone utility games

Let $A$ be a ground set. Each of finitely many players chooses one element from a nonempty finite set $S_i\subseteq A$. At a pure profile $s$, let $X$ be the set of elements chosen and $X_{-i}$ the set chosen by players other than $i$. Thus an element chosen by two players remains in $X_{-i}$ when one of them is omitted. Write $u_i(s)$ for player $i$'s real payoff and $V$ for a real-valued function on finite subsets of $A$.

The game is **valid** if $V$ has diminishing returns on all finite subsets of $A$ and the following bounds hold at every profile:

$$
\sum_i u_i(s)\le V(X),\qquad u_i(s)\ge V(X)-V(X_{-i})\quad\text{for every }i.
$$

It is **basic** if it is valid and every individual bound is an equality. **Monotonicity** is a separate condition: $V(B)\le V(C)$ whenever $B\subseteq C$ are finite subsets of $A$. Neither set-function condition is restricted to elements that appear in a profile.

## Remarks

Tardos and Wexler take $A=\bigcup_i S_i$. In that setting, submodularity and monotonicity are tested only on subsets of the union of available actions. With a larger ground set, the predicates above test $V$ on its unavailable elements as well.

## Sources

- É. Tardos and T. Wexler, [Network Formation Games and the Potential Function Method](https://www.cs.cornell.edu/~eva/agtchap19.pdf), in *Algorithmic Game Theory*, §19.4.3, p. 502 of the authors' chapter (properties (i)–(iii), basicness and monotonicity).
- A. Vetta, [Nash Equilibria in Competitive Societies, with Applications to Facility Location, Traffic Routing and Auctions](https://www.math.mcgill.ca/vetta/Research.dir/nash.ps), §2.3, pp. 7–8 of the author's manuscript (marginal and total payoff bounds).
