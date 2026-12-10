# Multiclass traffic equations for BCMP routing

A customer's routing state is a pair $(i,r)$: a station and its current class. Both index sets are finite. After service the next pair is $(j,s)$ with probability $p_{ir,js}$, independently of the past given $(i,r)$; the missing row mass is the probability of exit. A customer may change class. The allowed pairs are partitioned into routing chains $E$, with no internal routing between distinct chains.

In an **open chain**, customers enter from outside in a Poisson stream of constant rate $\lambda_E>0$, independently across open chains. An arrival enters pair $(j,s)\in E$ with probability $q_{js}$, where $\sum_{(j,s)\in E}q_{js}=1$. Take all pairs in the chain to be reachable from entry and able to reach exit. In a **closed chain**, the internal routing matrix is irreducible and stochastic, there is no external input, and the total population $K_E$ of the chain is fixed. It is the chain, not necessarily a single class label, whose population is conserved.

Write $a_{js}=\lambda_E q_{js}$ on open chains and $a_{js}=0$ on closed ones. The traffic weights $v_{ir}$ obey one equation per pair:

$$
v_{js}=a_{js}+\sum_{(i,r)\in E}v_{ir}p_{ir,js},\qquad (j,s)\in E.
$$

Use the open solution in units of visits per unit time. On each closed chain choose a positive solution of the homogeneous equations; its scale fixes units of relative traffic, not the actual throughput for $K_E$ customers. A network is mixed when it contains chains of both kinds.

## Depends on

- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md)
- [Traffic equations for an open Jackson network](open-jackson-traffic-equations.md)
- [Routing balance in a closed queueing network](routing-balance-in-a-closed-queueing-network.md)

## Proof depends on

## Sources

- F. Baskett, K. M. Chandy, R. R. Muntz and F. G. Palacios, [“Open, Closed, and Mixed Networks of Queues with Different Classes of Customers”](https://www.di.ens.fr/~busic/mar/projets/p248-baskett), *Journal of the ACM* 22 (1975), 248–260, §2.1, p. 250 (chains, entrances and exits), and §3.2, p. 253 (traffic equations for each chain and their open and closed scales). Here each open stream has constant rate.
- O. J. Boxma, [*Stochastic Performance Modelling*](https://www.win.tue.nl/~iadan/2WB60/lecturenotes.pdf), Eindhoven University of Technology, January 5, 2017, §§7.5–7.6, equations (7.10) and (7.12), and §7.7, p. 61. The displayed equations in the notes are single-class; the station–class indexing is from Baskett et al.
