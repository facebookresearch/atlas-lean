# Vehicle-indexed arc and service assignments

Fix natural numbers $n$ and $m$, customer labels $1,\ldots,n$, the depot label $0$, and vehicle labels $1,\ldots,m$. The directed arcs are all ordered pairs of distinct labels in $\{0,\ldots,n\}$. Customer $i$ has a nonnegative demand $q_i$, every vehicle has the same nonnegative capacity $Q$, and the arc from $i$ to $j$ has cost $c_{ij}$; the costs need not be symmetric.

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

- [Capacitated vehicle routing instances](cvrpinstance.md) supply the customer, vehicle, and capacity data; here the depot has label $0$ and the costs are given directly on directed arcs.

## Sources

- M. Chiarandini, *Scheduling, Timetabling and Routing*, DMP204, University of Southern Denmark, autumn 2009, [Lecture 25: Vehicle Routing](https://imada.sdu.dk/u/marco/Teaching/Fall2009/DM204/Slides/lec25-2x2.pdf), equations (14)–(21). The lecture uses the depot assignment variable $y_{0k}$ and fixes all $K$ vehicles to be used in (16). Here $u_k$ plays the depot variable's role without (16); the two displayed activation constraints make the convention for unused vehicles explicit.
