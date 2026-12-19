# All pure Nash routings on the four-corner network, including arbitrary-walk deviations

The two drivers simultaneously choose finite walks from $A$ to $C$ and from $B$ to $D$ on
the undirected square. The solo/shared charges per traversal are $AB:(3,6)$, $BC:(1,2)$,
$CD:(2,4)$ and $DA:(1,5)$; an edge is shared if both routes use it. Neither can reduce cost by any
unilateral reroute exactly when the second driver uses $BCD$ and the first uses either $ABC$
or $ADC$. These profiles are also exactly the pure equilibria when only simple paths are legal.

## Sources

- Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 4.17, p. 97 (pure equilibrium question on the labelled square). The equilibrium list and the result allowing arbitrary finite walks with per-traversal charges are proved here.
