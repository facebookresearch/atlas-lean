# Adjacency table of the implication graph

For a CNF formula $\varphi$, the hash map that
sends each literal over the variables of $\varphi$ to the list of its implication-graph
successors, that is, of the literals $m$ over the variables of $\varphi$ with an implication edge
from it to $m$.

It is built from the [list of the literals of $\varphi$](lit-list.md) by pairing each literal with
its [successor list](successors.md).

## Remarks

Its keys are the [literals over the variables of
$\varphi$](lit.md); looking up any such literal, with the empty list as default, returns exactly
its successor list, and the [implication graph](implication-graph.md) reads its out-neighbours
this way.
