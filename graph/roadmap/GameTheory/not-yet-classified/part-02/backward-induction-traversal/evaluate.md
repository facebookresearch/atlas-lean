# Costed backward induction

Evaluate every child of a decision node once, scanning their
values in action order. Return the payoff vector of the first child that maximizes the mover's
payoff, along with the total number of node visits and payoff comparisons. At a leaf the value
is its payoff vector and the cost is one. Payoffs are compared as real numbers at unit cost.

## Sources

- Y. Shoham and K. Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html), Revision 1.1 (2010), §5.1.4, Figure 5.6; the explicit unit-cost operation count is this definition's.
