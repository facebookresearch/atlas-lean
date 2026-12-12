# Integral three-index assignments correspond to depot routes

Take the [vehicle-indexed arc and service assignments](vehicle-indexed-arc-assignments.md), with binary variables and the service, degree, activation, and capacity constraints. Impose the [internal-arc inequalities](depot-cut-and-internal-arc-inequalities.md) for every vehicle, every nonempty customer set, and each distinguished member of that set.

The feasible assignments correspond bijectively to fleet plans: each vehicle stays unused or drives one directed cycle starting and ending at the depot, visiting at least one customer and repeating none. Each customer lies on exactly one vehicle's cycle, and the sum of demands on each cycle is at most $Q$. A single-customer cycle traverses both arcs $0\to i$ and $i\to 0$.

The map from plans to assignments sets $x_{kij}=1$ exactly on the arcs of vehicle $k$'s cycle, $y_{ki}=1$ exactly at the customers of that cycle, and $u_k=1$ exactly for a vehicle with a cycle. The plan costs the sum of the $c_{ij}$ over its traversed arcs, so its cost is $\sum_k\sum_{i\ne j}c_{ij}x_{kij}$. Replacing the binary domains by $[0,1]$ and retaining every constraint gives a minimization problem whose optimal value is a lower bound on the routing optimum when the instance is feasible.

## Depends on

- [Vehicle-indexed arc and service assignments](vehicle-indexed-arc-assignments.md)
- [Depot cuts and internal-arc inequalities](depot-cut-and-internal-arc-inequalities.md)

## Proof depends on

- [Depot cuts and internal-arc inequalities](depot-cut-and-internal-arc-inequalities.md)

## Sources

- R. Lahyani, L. C. Coelho and J. Renaud, *Alternative formulations and improved bounds for the multi-depot fleet size and mix vehicle routing problem*, OR Spectrum 40 (2018), 125–157, <https://doi.org/10.1007/s00291-017-0494-y>, §2 and §2.1, model F1 and its interpretation, particularly (2)–(8) and (12). This is the single-depot, equal-capacity, zero fixed-cost instance of their vehicle-indexed model, with the asymmetric arc convention from §2. The printed F1 uses edge multiplicities for the symmetric case, including multiplicity two for a single-customer trip; in the directed version these are two distinct arcs. Their restriction (12) is the at-most-one-trip constraint.
- M. Chiarandini, *Scheduling, Timetabling and Routing*, DMP204, University of Southern Denmark, autumn 2009, [Lecture 25: Vehicle Routing](https://imada.sdu.dk/u/marco/Teaching/Fall2009/DM204/Slides/lec25-2x2.pdf), equations (14), (15), (17)–(21), for the directed arc variables, degree equations and outgoing cuts, and slide 13 for the lower bound from relaxation. This page does not use the fleet-count equation (16).
