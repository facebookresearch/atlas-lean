# FCFS station state and weight in a BCMP network

At a type 1 station $i$ the first customer in arrival order is served. All visiting classes have the same exponential service law. Allow a common total completion rate $\mu_i(k)>0$ when $k\ge1$ customers are present; there is no service in the empty state. The detailed state is a word $x_i=(r_1,\ldots,r_n)$ of class labels, earliest first. Counts alone do not specify which class will depart next.

For traffic weights $v_{ir}$, the local weight of this word is

$$
f_i(x_i)=\frac{\prod_{\ell=1}^{n}v_{i r_\ell}}{\prod_{k=1}^{n}\mu_i(k)},\qquad f_i(\varnothing)=1.
$$

A constant busy rate gives the single-server weight. For a single class with $c_i$ identical exponential servers of rate $\mu_i$, the total rate is $\min(k,c_i)\mu_i$. This count representation of parallel servers does not say that a multiclass FCFS station may use unequal exponential rates for different classes.

## Depends on

- [Multiclass traffic equations for BCMP routing](bcmp-multiclass-traffic-equations.md)
- [The memoryless property characterizes the exponential law](../../distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/memoryless-property-characterizes-the-exponential-law.md)
- [Mms Death Rate](../markovian-queues/mms-death-rate.md)

## Proof depends on

## Sources

- F. Baskett, K. M. Chandy, R. R. Muntz and F. G. Palacios, [“Open, Closed, and Mixed Networks of Queues with Different Classes of Customers”](https://www.di.ens.fr/~busic/mar/projets/p248-baskett), *Journal of the ACM* 22 (1975), 248–260, §2.1, condition 1 and its note, pp. 250–251; §2.3, p. 251; §3.2, pp. 253–254; §5, p. 256 (occupancy-dependent rate multiplier).
- O. J. Boxma, [*Stochastic Performance Modelling*](https://www.win.tue.nl/~iadan/2WB60/lecturenotes.pdf), Eindhoven University of Technology, January 5, 2017, §7.7, item 2 and the paragraph on class-independent FCFS rates, pp. 60–61.
