# Exact deadline from a fixed opening vertex

On a finite undirected tree, fix a first-token opening vertex $c$ and a natural round budget
$t$. After seeing $c$, the second token may choose any vertex. The cop can force capture by
$t$ for every choice exactly when every vertex is within graph distance $t$ of $c$. Thus the
least deadline from $c$ is its eccentricity, the maximum of those distances. Both players
may stay put and initial coincidence costs zero rounds.

## Sources

- Abbas Mehrabian, [*The capture time of grids*](https://arxiv.org/pdf/1008.4424v2), arXiv:1008.4424v2, 31 October 2010, §2, Theorem 1; fixed-opening refinement proved here.
