# Linear-work backward induction

On every finite, explicitly represented perfect-information
game tree, the scan returns the payoff vector of a pure subgame-perfect equilibrium. Counting
one operation per node visit or comparison of two continuation payoffs, it takes at most
$2N-1$ operations on a tree with $N$ positions; ties do not require exploring a subtree again.

## Sources

- Y. Shoham and K. Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html), Revision 1.1 (2010), §5.1.4, pp. 124–125, describes a linear traversal for an equilibrium payoff vector. Here the bound $2N-1$ counts the full evaluator’s node visits and payoff comparisons.
