# Depot cuts and internal-arc inequalities

Take the [vehicle-indexed arc and service assignments](vehicle-indexed-arc-assignments.md) and assume their customer out-degree equations. For every vehicle $k$, every nonempty set $S$ of customers, and every $h\in S$, the inequalities

$$
\sum_{i\in S,\;j\notin S} x_{kij}\ge y_{kh}
\qquad\text{and}\qquad
\sum_{i,j\in S,\;i\ne j} x_{kij}\le \sum_{i\in S\setminus\{h\}} y_{ki}
$$

are equivalent. In the outgoing sum, $j$ ranges over all vertices, including the depot. Neither capacity nor a positive lower bound on demands is needed for the equivalence.

## Depends on

- [Vehicle-indexed arc and service assignments](vehicle-indexed-arc-assignments.md)

## Proof depends on

- [Vehicle-indexed arc and service assignments](vehicle-indexed-arc-assignments.md), specifically the customer out-degree equations.

## Sources

- M. Chiarandini, *Scheduling, Timetabling and Routing*, DMP204, University of Southern Denmark, autumn 2009, [Lecture 25: Vehicle Routing](https://imada.sdu.dk/u/marco/Teaching/Fall2009/DM204/Slides/lec25-2x2.pdf), equations (17) and (19). The internal-arc form follows by summing (17) over $S$, partitioning the sum by whether the destination is in $S$, and subtracting $y_{kh}$.
