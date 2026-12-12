# Vehicle-indexed arc and service assignments

Fix natural numbers $n$ and $m$, customer labels $1,\ldots,n$, the depot label $0$, and vehicle labels $1,\ldots,m$. The directed arcs are all ordered pairs of distinct labels in $\{0,\ldots,n\}$. Customer $i$ has a real demand $q_i\ge0$, every vehicle has the same real capacity $Q\ge0$, and the arc from $i$ to $j$ has real cost $c_{ij}$; the costs need not be symmetric.

The binary variables $x_{kij}$ indicate arc use by vehicle $k$, $y_{ki}$ indicate its service of customer $i$, and $u_k$ indicate whether the vehicle is used. An assignment satisfies the service, degree, activation, and capacity constraints when

$$
\begin{aligned}
\sum_k y_{ki}&=1 &&\text{for each customer } i,\\
\sum_{j\ne i}x_{kij}&=\sum_{j\ne i}x_{kji}=y_{ki} &&\text{for each } k \text{ and customer } i,\\
\sum_{j\ne 0}x_{k0j}&=\sum_{j\ne 0}x_{kj0}=u_k &&\text{for each } k,\\
y_{ki}&\le u_k &&\text{for each } k \text{ and customer } i,\\
\sum_{i=1}^n q_i y_{ki}&\le Q u_k &&\text{for each } k.
\end{aligned}
$$

The assignment's cost is $\sum_k\sum_{i\ne j}c_{ij}x_{kij}$. These constraints do not impose connectivity. Zero demands are allowed, and an unused vehicle serves no customer, even one with zero demand. Empty index sets use empty sums.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Chiarandini, *Scheduling, Timetabling and Routing*, DMP204, University of Southern Denmark, autumn 2009, [Lecture 25: Vehicle Routing](https://imada.sdu.dk/u/marco/Teaching/Fall2009/DM204/Slides/lec25-2x2.pdf), equations (14), (15), (17), and (18) for the directed objective, customer assignment, degree, and capacity constraints. The lecture puts the vehicle index last and uses $y_{0k}$ for the depot visit. Its separate fleet-count constraint (16) is not used here.
- R. Lahyani, L. C. Coelho and J. Renaud, *Alternative formulations and improved bounds for the multi-depot fleet size and mix vehicle routing problem*, OR Spectrum 40 (2018), 125–157, <https://doi.org/10.1007/s00291-017-0494-y>, §2 and §2.1, model F1, (1)–(4), (8)–(12). We use the optional-vehicle convention of F1 with one depot, equal capacities, zero fixed costs, and directed arcs instead of edge multiplicities. F1 uses $n$ copies of each vehicle type; the number $m$ here is an independent input. The model excludes loops and counts each vehicle separately. Here $u_k$ is the depot visit indicator; $Q u_k$ expresses the same load condition as (8) in the presence of (4), since an unused vehicle has no assigned customers.
