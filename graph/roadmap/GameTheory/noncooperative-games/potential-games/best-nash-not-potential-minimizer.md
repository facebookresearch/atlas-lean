# The best Nash equilibrium need not minimize the potential

Consider the three-player
fair connection game on a network of directed edges with one sink: each player can take its own
bypass, an edge of cost $6/5$ from its source to the sink, or its own access edge, of cost $0$,
from its source to a hub, followed by the shared trunk, of cost $2$, from the hub to the sink;
each edge's cost is split equally among its users. Then
1. the profile in which every player uses the trunk is the unique socially optimal profile, of
   cost $2$; it is a pure Nash equilibrium, and its Rosenthal potential is $11/3$;
2. the profile in which every player takes its bypass is a pure Nash equilibrium of cost
   $18/5$, and it is the unique minimizer of the Rosenthal potential.

Here the cost of a profile is the total cost of the edges it uses, and the Rosenthal potential
of a profile is $\sum_e c_e H(n_e)$, where $n_e$ is the number of players using the edge $e$.

Source's version: Tardos and Wexler distinguish selecting an equilibrium by potential from selecting
one by social cost (§19.3.3). Exercise 19.14 asks the reader to separate these choices in a network
with shared edge costs. The three-player network realises the example on the ATLAS card “Atomic
congestion efficiency”; the exercise specifies neither the graph nor its edge costs.

## Sources

- Éva Tardos and Tom Wexler, "Network Formation Games and the Potential Function Method", in N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*, Cambridge University Press, 2007, Chapter 19, §19.3 and Exercise 19.14 (read in the chapter as posted by É. Tardos at Cornell University).
