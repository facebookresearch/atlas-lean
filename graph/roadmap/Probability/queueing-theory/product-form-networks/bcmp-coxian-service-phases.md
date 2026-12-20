# Coxian service phases at a BCMP station

At a given station and class, a finite Coxian service requirement starts in phase $1$. In phase $h\in\{1,\ldots,H\}$ it needs an independent exponential amount of service of rate $\nu_h>0$. On completing that phase it advances to $h+1$ with probability $c_h$ and otherwise finishes the visit. Take $0<c_h\le 1$ for $h<H$, $c_H=0$, and independent continuation decisions. The exponential amounts are measured in units of service, not time spent waiting or preempted.

The probability of reaching phase $h$ is $A_h=\prod_{k<h}c_k$, with $A_1=1$. Thus $b_h=A_h/\nu_h$ is the mean work contributed by that phase per visit, including visits that never reach it; the mean total work is $b=\sum_{h=1}^H b_h$. We write $b_{irh}$ and $b_{ir}$ when the station $i$ and class $r$ matter. In the detailed state one keeps the current phase instead of the amount already served within it: the remaining work in an unfinished exponential phase is memoryless.

## Depends on

- [Is Coxian](../../../Biology/phylogenetics/tree-shape-and-balance/phase-type-diversification-models/is-coxian.md)
- [The memoryless property characterizes the exponential law](../../distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/memoryless-property-characterizes-the-exponential-law.md)

## Proof depends on

## Sources

- F. Baskett, K. M. Chandy, R. R. Muntz and F. G. Palacios, [“Open, Closed, and Mixed Networks of Queues with Different Classes of Customers”](https://www.di.ens.fr/~busic/mar/projets/p248-baskett), *Journal of the ACM* 22 (1975), 248–260, §2.2 and Figure 1, p. 251 (exponential stages, continuation and exit); §3.2, Figure 3 and the phase factors, pp. 253–254. The construction here uses actual probabilities and positive rates, not a representation of every service law.
