# Occupancy of a delay station in a closed two-station network

A population of $K\ge1$ customers alternates between two stations. At station 1 each customer receives immediate service from its own server, with independent service times of finite positive mean $1/\mu_1$. Station 2 is a single FCFS server with independent exponential service times of rate $\mu_2>0$. Let $N_i$ be the number at station $i$ in equilibrium. With $a=\mu_2/\mu_1$,

$$
\Pr(N_1=k,\ N_2=K-k)=\frac{a^k/k!}{\displaystyle\sum_{j=0}^{K}a^j/j!},\qquad 0\le k\le K.
$$

The factorial belongs to the delay station. Its occupancy has a Poisson weight truncated at $K$, not an unrestricted Poisson law independent of the FCFS station.

## Proof sketch

The closed traffic equations for alternation give equal visit weights. In Boxma's equation (7.13), choosing both equal to $\mu_2$ leaves $a^k/k!$ for station 1 and $1$ for station 2. Normalize over $k=0,\ldots,K$ to get (7.14). Boxma states the general-service insensitivity used in (7.13) without proof. For Coxian service, the [BCMP class-count law](bcmp-class-count-product-form.md) supplies the station weights directly.

## Depends on

- [Routing balance in a closed queueing network](routing-balance-in-a-closed-queueing-network.md)
- [Infinite-server station state and weight in a BCMP network](bcmp-infinite-server-station.md)
- [Stationary product form for a closed queueing network](stationary-product-form-for-a-closed-queueing-network.md)

## Proof depends on

- [Routing balance in a closed queueing network](routing-balance-in-a-closed-queueing-network.md)

## Expansion

Link a proof of the closed-network insensitivity step for arbitrary finite-mean delay times; the finite Coxian count formula by itself does not justify passage to general service.

## Sources

- O. J. Boxma, [*Stochastic Performance Modelling*](https://www.win.tue.nl/~iadan/2WB60/lecturenotes.pdf), Eindhoven University of Technology, January 5, 2017, §7.7, item 2 and Remark 7.13, equations (7.13)–(7.14), pp. 60–61. The algebraic reduction is given there; insensitivity for general delay times is stated without proof.
- F. Baskett, K. M. Chandy, R. R. Muntz and F. G. Palacios, [“Open, Closed, and Mixed Networks of Queues with Different Classes of Customers”](https://www.di.ens.fr/~busic/mar/projets/p248-baskett), *Journal of the ACM* 22 (1975), 248–260, §4.1, pp. 254–255 (FCFS and infinite-server factors for the phase model).
