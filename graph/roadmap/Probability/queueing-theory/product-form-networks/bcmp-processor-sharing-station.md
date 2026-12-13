# Processor-sharing station state and weight in a BCMP network

At a type 2 station $i$ one unit of service effort is shared equally. With $n>0$ customers, each receives service at speed $1/n$. For Coxian service let $m_{rh}$ count the customers of class $r$ currently in phase $h$. The array $x_i=(m_{rh})$ is the local state; $n=\sum_{r,h}m_{rh}$. No arrival order is needed. If a class-$r$ phase-$h$ service requirement has rate $\nu_{irh}$ per unit of work, the total rate of completions of that phase is $m_{rh}\nu_{irh}/n$ when $n>0$.

With traffic weight $v_{ir}$ and mean phase contribution $b_{irh}$, the local weight is

$$
f_i(x_i)=n!\prod_{r,h}\frac{(v_{ir}b_{irh})^{m_{rh}}}{m_{rh}!}.
$$

The empty array of customers has weight one. The factor $n!$ distinguishes shared capacity from a station where every customer has a server. For the single-queue result beyond phase models, see the [insensitive equilibrium law of a symmetric queue](../../../ComputerScience/computer-systems/queueing-networks/symmetric-queue-insensitive-equilibrium.md).

## Depends on

- [Multiclass traffic equations for BCMP routing](bcmp-multiclass-traffic-equations.md)
- [Coxian service phases at a BCMP station](bcmp-coxian-service-phases.md)

## Proof depends on

## Sources

- F. Baskett, K. M. Chandy, R. R. Muntz and F. G. Palacios, [“Open, Closed, and Mixed Networks of Queues with Different Classes of Customers”](https://www.di.ens.fr/~busic/mar/projets/p248-baskett), *Journal of the ACM* 22 (1975), 248–260, §2.1, condition 2, p. 250; §§2.2–2.3, p. 251; §3.2, type 2 factor, p. 254.
- O. J. Boxma, [*Stochastic Performance Modelling*](https://www.win.tue.nl/~iadan/2WB60/lecturenotes.pdf), Eindhoven University of Technology, January 5, 2017, §7.7, item 1, p. 60 (equal sharing and the general-service count law, stated without proof).
