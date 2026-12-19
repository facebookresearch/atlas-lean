# Weighted congestion games with nonlinear delays may lack pure equilibria

A two-player single-commodity weighted network [congestion game](../../potential-games/congestion-game.md) is given by a finite directed multigraph, described by the tail and the head of each arc, with a source and a sink and at least one simple path from the source to the sink, and by weights $w_1, w_2 > 0$. Each player $i$ chooses a simple path from the source to the sink. The load of an arc is the total weight of the players whose paths use it, and player $i$ pays $w_i$ times the sum, over the arcs of its path, of their delays at their loads.

There is such a game in which the delay of each arc $e$ at load $x$ is $a_e x^2 + b_e x + c_e$ with $a_e, b_e, c_e \ge 0$, and which has no [pure Nash equilibrium](../../potential-games/is-pure-nash.md).

## Related topics

- [Weighted congestion games with affine latencies are weighted potential games](../../atomic-congestion-games-with-affine-delays/atomic-congestion-efficiency/weighted-congestion-games-with-affine-latencies-are-weighted-potential-games.md): with affine latencies, weighted congestion games are weighted potential games.

## Sources

- M. Goemans, V. Mirrokni, A. Vetta, "Sink Equilibria and Convergence", FOCS 2005, §4.1 and Figure 1 (pp. 5–6 of the published version posted on Goemans' page), <https://math.mit.edu/~goemans/PAPERS/GoemansMirrokniVetta-2005-SinkEquilibriaAndConvergence.pdf>.
- T. Harks, M. Klimm, "On the existence of pure Nash equilibria in weighted congestion games", Mathematics of Operations Research 37(3) (2012); ICALP 2010; numbering of the preprint of 7 December 2010: Definition 2.1 (p. 5) and the account of Goemans, Mirrokni and Vetta's instance (p. 2).
