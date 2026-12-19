# The best Nash equilibrium need not minimize the potential

There is a three-player single-sink fair connection game on a directed network, in which each player $i$ reaches a shared trunk of cost $2$ from its own source $s_i$ by an edge of cost $0$, and has its own bypass of cost $6/5$ from $s_i$ to the sink, such that the socially optimal profile is a pure Nash equilibrium of cost $2$ with Rosenthal potential $11/3$, while the all-bypass profile is a pure Nash equilibrium of cost $18/5$ that is the unique minimizer of the potential.

## Proof sketch

Direct computation: the potential of the shared profile is $2 H_3 = 11/3$, which exceeds $3 \cdot 6/5 = 18/5$; both profiles are checked to be equilibria.

## Depends on

- [Fair connection game on a network](fair-connection-game-on-a-network.md)
- [Rosenthal's potential for fair cost sharing](../../potential-games/fair-cost-sharing-potential-eq.md)

## Sources

- Eva Tardos and Tom Wexler, "Network Formation Games and the Potential Function Method", Algorithmic Game Theory, Cambridge University Press, 2007, Section 19.3 and Exercise 19.14, which asks for such an example without giving one; the instance above is not in the chapter.
