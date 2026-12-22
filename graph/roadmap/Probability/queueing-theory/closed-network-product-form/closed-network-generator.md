# Queue-length generator of a closed single-server network

For fixed population $K\ge1$, real parameters $\mu_i$ and a routing matrix $P$, a state is a
multiset of $K$ station labels. For positive service rates these parameters specify exponential
service at each occupied station and routing from $i$ to $j$ with probability $p_{ij}$.
For $i\ne j$ the rate of moving one customer from $i$ to $j$ is $\mu_i p_{ij}$, provided $i$ is
occupied; other off-diagonal rates vanish. The diagonal is minus the sum of outgoing rates,
excluding routings back to the same station.

## Sources

- O. J. Boxma, *Stochastic Performance Modelling*, [§7.2 and §7.6, pp. 52 and 58–59](https://www.win.tue.nl/~iadan/2WB60/lecturenotes.pdf#page=52), for the service and routing model. The matrix here records state-changing transitions.
