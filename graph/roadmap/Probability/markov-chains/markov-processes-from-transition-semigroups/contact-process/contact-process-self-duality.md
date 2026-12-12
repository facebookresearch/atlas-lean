# Self-duality of the contact process

The contact process on $\mathbb{Z}^d$ is self-dual: the probability that the process started from $A$ meets $B$ at time $t$ is symmetric in $A$ and $B$.

Fix $d \ge 1$ and infection rate $\lambda > 0$. In the **contact process** $(\xi_t)_{t \ge 0}$ on $\mathbb{Z}^d$ (viewed as the set $\xi_t \subset \mathbb{Z}^d$ of infected sites), each infected site recovers to healthy at rate $1$, and each healthy site becomes infected at rate $\lambda$ times its number of infected nearest neighbors. Then, for all subsets $A, B \subset \mathbb{Z}^d$ and all $t \ge 0$,

$$
\mathbb{P}^A\bigl(\xi_t \cap B \ne \emptyset\bigr) = \mathbb{P}^B\bigl(\xi_t \cap A \ne \emptyset\bigr).
$$

## Depends on

- [Harris graphical construction of interacting particle systems](../../../stochastic-processes/interacting-particle-systems/harris-graphical-construction-of-ips.md)

## Proof depends on

- [Harris graphical construction of interacting particle systems](../../../stochastic-processes/interacting-particle-systems/harris-graphical-construction-of-ips.md)

## Sources

- T. M. Liggett, *Interacting Particle Systems*, Classics in Mathematics, Springer (2005), [Springer](https://link.springer.com/book/10.1007/b138374), Chapter VI, Section 1.
- T. M. Liggett, *Stochastic Interacting Systems: Contact, Voter and Exclusion Processes*, Grundlehren der mathematischen Wissenschaften 324, Springer (1999), [Springer](https://link.springer.com/book/10.1007/978-3-662-03990-8), Chapter I, Section 1.
