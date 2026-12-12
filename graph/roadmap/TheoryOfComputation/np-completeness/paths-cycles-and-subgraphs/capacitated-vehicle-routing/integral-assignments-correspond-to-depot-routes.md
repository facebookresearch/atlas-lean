# Integral three-index assignments correspond to depot routes

Take the [vehicle-indexed arc and service assignments](vehicle-indexed-arc-assignments.md), with binary variables and the service, degree, activation, and capacity constraints. Impose the [internal-arc inequalities](depot-cut-and-internal-arc-inequalities.md) for every vehicle, every nonempty customer set, and each distinguished member of that set.

The feasible assignments correspond bijectively to fleet plans: each vehicle stays unused or drives one directed cycle starting and ending at the depot, visiting at least one customer and repeating none. Each customer lies on exactly one vehicle's cycle, and the sum of demands on each cycle is at most $Q$. A single-customer cycle traverses both arcs $0\to i$ and $i\to 0$. The cost of the plan is the cost of the assignment, $\sum_k\sum_{i\ne j}c_{ij}x_{kij}$. Thus the optimal value of the continuous relaxation is a lower bound on the routing optimum when the instance is feasible.

## Depends on

- [Vehicle-indexed arc and service assignments](vehicle-indexed-arc-assignments.md)
- [Depot cuts and internal-arc inequalities](depot-cut-and-internal-arc-inequalities.md)
- [Length of a route](route-length.md), here using directed arc costs and depot label $0$.

## Proof depends on

- [Depot cuts and internal-arc inequalities](depot-cut-and-internal-arc-inequalities.md)

## Sources

- M. Chiarandini, *Scheduling, Timetabling and Routing*, DMP204, University of Southern Denmark, autumn 2009, [Lecture 25: Vehicle Routing](https://imada.sdu.dk/u/marco/Teaching/Fall2009/DM204/Slides/lec25-2x2.pdf), three-index arc-flow formulation, equations (14)–(21), and the following slide on lower bounds from the relaxation. The optional-vehicle convention is given on the assignment page.
