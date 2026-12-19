# Depot cuts and internal-arc inequalities

Take the [vehicle-indexed arc and service assignments](vehicle-indexed-arc-assignments.md) and assume their customer out-degree equations. For each vehicle $k$, nonempty customer set $S$, and $h\in S$, the generalized subtour elimination constraint has an outgoing-cut form and an internal-arc form:

$$
\sum_{i\in S,\;j\notin S} x_{kij}\ge y_{kh}
\qquad\text{and}\qquad
\sum_{i,j\in S,\;i\ne j} x_{kij}\le \sum_{i\in S\setminus\{h\}} y_{ki}
$$

The outgoing sum has $j$ ranging over all vertices outside $S$, including the depot. The two forms are equivalent given the customer out-degree equations: the sum of those degrees over $S$ is the sum of the internal and outgoing arc counts. Neither capacity nor a positive lower bound on demands is needed.

## Depends on

- [Vehicle-indexed arc and service assignments](vehicle-indexed-arc-assignments.md)

## Proof depends on

- [Vehicle-indexed arc and service assignments](vehicle-indexed-arc-assignments.md), specifically the customer out-degree equations.

## Sources

- M. Chiarandini, *Scheduling, Timetabling and Routing*, DMP204, University of Southern Denmark, autumn 2009, [Lecture 25: Vehicle Routing](https://imada.sdu.dk/u/marco/Teaching/Fall2009/DM204/Slides/lec25-2x2.pdf), equations (17) and (19), for the directed degree equation and outgoing cut. The inner index in (19) is misprinted as $i\notin S$; it is $j\notin S$ in the outgoing arc sum.
- R. Lahyani, L. C. Coelho and J. Renaud, *Alternative formulations and improved bounds for the multi-depot fleet size and mix vehicle routing problem*, OR Spectrum 40 (2018), 125–157, <https://doi.org/10.1007/s00291-017-0494-y>, §2.1, model F1, inequality (7), for the internal-arc form with undirected edge multiplicities. In the directed form one counts each internal arc in its own orientation; for a singleton $S$, both sides of the internal-arc inequality are zero.
