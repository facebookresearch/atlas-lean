# Infinite-server station state and weight in a BCMP network

At a type 3 station $i$, every arriving customer starts service immediately and receives service at unit speed, regardless of the number present. It is enough to have a server for every customer in every feasible state. With Coxian service the state $x_i=(m_{rh})$ records the number of class-$r$ customers in each phase $h$, without any ordering. A phase with $m_{rh}$ customers and rate $\nu_{irh}$ per customer completes at total rate $m_{rh}\nu_{irh}$.

For traffic weights $v_{ir}$ and mean phase contributions $b_{irh}$ the local weight is

$$
f_i(x_i)=\prod_{r,h}\frac{(v_{ir}b_{irh})^{m_{rh}}}{m_{rh}!}.
$$

There is no factorial of the *total* number of customers in the numerator. The empty state has weight one. Compare the [Poisson occupancy of an isolated infinite-server queue](../infinite-server-and-loss-systems/poisson-occupancy-of-the-mg-infinity-queue.md).

## Depends on

- [Multiclass traffic equations for BCMP routing](bcmp-multiclass-traffic-equations.md)
- [Coxian service phases at a BCMP station](bcmp-coxian-service-phases.md)

## Proof depends on

## Sources

- F. Baskett, K. M. Chandy, R. R. Muntz and F. G. Palacios, [“Open, Closed, and Mixed Networks of Queues with Different Classes of Customers”](https://www.di.ens.fr/~busic/mar/projets/p248-baskett), *Journal of the ACM* 22 (1975), 248–260, §2.1, condition 3, p. 250; §2.3, p. 251; §3.2, type 3 factor, p. 254.
- O. J. Boxma, [*Stochastic Performance Modelling*](https://www.win.tue.nl/~iadan/2WB60/lecturenotes.pdf), Eindhoven University of Technology, January 5, 2017, §7.7, item 2 and Remark 7.13, pp. 60–61 (infinite-server insensitivity and the factorial in the two-station example).
