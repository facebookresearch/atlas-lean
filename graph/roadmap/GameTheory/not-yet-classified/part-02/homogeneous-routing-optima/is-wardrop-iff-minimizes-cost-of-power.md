# Wardrop equilibria are exactly the minimum-cost flows for common-degree power delays

Take a finite nonatomic routing instance with commodities, paths and edges, and fix the demand
for each commodity. Every edge at nonnegative load $x$ has delay $a_e x^p$, with $a_e\ge0$
and the same real $p\ge0$ on every edge. For $p=0$ the power is one even at zero load.
A feasible path flow uses only minimum-delay paths for each commodity if and only if its total
travel time is minimal over all feasible flows for these demands. This includes the case of
zero optimal cost, without dividing by that cost.

## Sources

- A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016, Exercise 8.3, p. 166, asks for price of anarchy one with unit demand between one origin and destination and linear delays without intercepts. The equivalence with cost minimization for multiple commodities, zero cost and all common real degrees $p\ge0$ is proved here.
