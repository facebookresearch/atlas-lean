# Kuhn's theorem on behavior strategies

Let player $i$ have perfect recall in a [finite extensive-form game](finite-extensive-form-game-with-information-sets.md) with arbitrary chance laws. Let $\mu$ be a [mixed strategy](mixed-strategy.md) of player $i$ and $\nu$ any [behavior strategy](behavior-strategy.md) of player $i$. Define the behavior strategy $\beta$ of player $i$ as follows: at an information set $h$ of $i$, $\beta(h)$ is the conditional law, under $\mu$, of the plan's action at $h$ given that the plan agrees with $i$'s own past moves leading to $h$; if that own past has probability zero under $\mu$, then $\beta(h) = \nu(h)$. Then for every profile of [pure strategies](pure-strategy.md) of the other players, $\mu$ and $\beta$ induce the same probability distribution over terminal histories; that is, $\mu$ is realization equivalent to the behavior strategy $\beta$.

## Sources

- Bernhard von Stengel, "Equilibrium Computation for Two-Player Games in Strategic and Extensive Form", Algorithmic Game Theory, Cambridge University Press, 2007.
- M. J. Osborne and A. Rubinstein, *A Course in Game Theory*, MIT Press, 1994, §11.4, Proposition 214.1 and the converse argument on pp. 213–215.
- H. W. Kuhn, "Extensive games and the problem of information", in *Contributions to the Theory of Games II*, Annals of Mathematics Studies 28, Princeton University Press, 1953, 193–216.
