# Occupancy of a delay station in a closed two-station network

The equilibrium occupancy of the delay station has a Poisson weight truncated at the total population. It depends on the delay-time distribution only through its mean.

A fixed population of $K\ge1$ customers alternates between two stations, with no external arrivals or departures. Station 1 has enough servers that every customer starts service immediately, and its service times have a common law on $[0,\infty)$ with finite positive mean $1/\mu_1$. Station 2 is a single first-come, first-served server with exponential service times of rate $\mu_2>0$. All service times on successive visits are independent. Let $N_i$ be the number at station $i$ in equilibrium, and set $a=\mu_2/\mu_1$. Then

$$
\Pr(N_1=k,\,N_2=K-k)=\frac{a^k/k!}{\displaystyle\sum_{j=0}^{K}a^j/j!},\qquad k=0,\ldots,K.
$$

The factorial belongs to the delay station. The two counts have the fixed sum $K$; this is not an unrestricted Poisson law independent of the FCFS count.

## Depends on

- [Infinite-server station state and weight in a BCMP network](bcmp-infinite-server-station.md)
- [FCFS station state and weight in a BCMP network](bcmp-fcfs-station.md)
- [Exponential Law](../../stochastic-processes/coalescence-and-consensus-limit-laws/exponential-law.md)
- [Independence of σ-fields, random variables and events](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Poisson law as a probability measure](../../central-limit-theorems/poisson-limit-theorem/poisson-prob-measure.md)

## Proof depends on

- [Stationary residual-workload law under single-class count balance](single-class-residual-workload-count-balance.md)
- [The memoryless property characterizes the exponential law](../../distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/memoryless-property-characterizes-the-exponential-law.md)
- [Point probabilities of the Poisson law](../../central-limit-theorems/poisson-limit-theorem/poisson-prob-measure-real-singleton.md)

## Informally uses

- [Routing balance in a closed queueing network](routing-balance-in-a-closed-queueing-network.md)
- [Class-count stationary distribution in a BCMP network](bcmp-class-count-product-form.md)
- [Insensitivity of the Erlang loss formula](../infinite-server-and-loss-systems/insensitivity-of-the-erlang-loss-formula.md)

## Sources

- O. J. Boxma, [*Stochastic Performance Modelling*](https://www.win.tue.nl/~iadan/2WB60/lecturenotes.pdf), Eindhoven University of Technology, January 5, 2017, §7.2, p. 52 (fixed population and independent services), and §7.7, item 2 and Remark 7.13, Eqs. (7.13)–(7.14), pp. 60–61 (the stated two-station law and the comparison with the loss system).
- S. Zachary, [“A note on insensitivity in stochastic networks”](https://doi.org/10.1239/jap/1175267175), *Journal of Applied Probability* 44 (2007), 238–248, §2, p. 240 (the capped-arrival Erlang model), Theorem 1 and Eqs. (1)–(2), p. 241, and its proof, pp. 241–243 (the general-workload result).
- F. Baskett, K. M. Chandy, R. R. Muntz and F. G. Palacios, [“Open, Closed, and Mixed Networks of Queues with Different Classes of Customers”](https://www.di.ens.fr/~busic/mar/projets/p248-baskett), *Journal of the ACM* 22 (1975), 248–260, §2.1, conditions 1 and 3, p. 250 (FCFS and delay station assumptions), and §4.1, pp. 254–255 (the two station factors within the phase model).
