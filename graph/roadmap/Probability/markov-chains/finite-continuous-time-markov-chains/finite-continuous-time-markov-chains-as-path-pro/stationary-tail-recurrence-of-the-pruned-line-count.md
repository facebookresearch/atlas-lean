# Stationary tail recurrence of the pruned lookdown line count

Let $\sigma>0$, $\theta\ge0$ and $\nu_0+\nu_1=1$ with $\nu_0,\nu_1\ge0$. Let $\rho$ be the [stationary law of the zero-based pruned lookdown line count](non-explosion-and-stationary-law-of-the-pruned-line-count.md). For $n\ge0$ define its tail by $a_n=\sum_{j\ge n}\rho_j$. In the one-based convention of Lenz et al., this is $a_n=\mathbb P(L_0>n)$.

**Proposition.** We have $a_0=1$, $a_n\to0$ as $n\to\infty$, and for each $n\ge1$,

$$
(n+1+\theta\nu_1)a_{n+1}-(n+1+\sigma+\theta)a_n+\sigma a_{n-1}=0.
$$

## Depends on

- [Non-explosion and stationarity of the pruned lookdown line count](non-explosion-and-stationary-law-of-the-pruned-line-count.md)

## Proof depends on

- [Generator of the pruned lookdown ancestral selection graph line count](pruned-lookdown-asg-line-counting-generator-froz.md), for the rates crossing a fixed level.

## Expansion

Sum the stationary balance $\rho Q=0$ over the finite set $\{0,\ldots,n-1\}$. The only jump out of this set is $n-1\to n$ at rate $n\sigma$. From each state $j\ge n$, there are $n$ destinations inside the set, each contributing $\theta\nu_0$ to the inward rate. From state $n$ the unit jump to $n-1$ contributes an additional $n(n+1)+n\theta\nu_1$. For $j>n$ the rate into the set is the same $n\theta\nu_0$ from each state, so the incoming sum weighted by $\rho$ is finite. The balance is

$$
n\sigma\rho_{n-1}=n(n+1+\theta\nu_1)\rho_n+n\theta\nu_0 a_n.
$$

Divide by $n$ and substitute $\rho_{n-1}=a_{n-1}-a_n$ and $\rho_n=a_n-a_{n+1}$. Using $\nu_0+\nu_1=1$ gives the displayed recurrence. The two boundary conditions follow because $\rho$ is a probability law on $\mathbb N_0$.

## Sources

- U. Lenz, S. Kluth, E. Baake and A. Wakolbinger, [*Looking down in the ancestral selection graph: a probabilistic approach to the common ancestor type distribution*](https://doi.org/10.1016/j.tpb.2015.01.005), *Theoretical Population Biology* 103 (2015), 27–37. [Author manuscript](https://arxiv.org/abs/1409.0642v2), Eq. (4) and Proposition 6 for the recurrence, Eqs. (5)–(6) for $a_0=1$ and $a_n\to 0$, and Eqs. (9)–(11) for the rates and stationary balance.
