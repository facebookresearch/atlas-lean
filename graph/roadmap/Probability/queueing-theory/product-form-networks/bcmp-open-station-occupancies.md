# Station occupancies in an open BCMP network

Consider the wholly open BCMP network with constant Poisson input and the finite-phase station models. Assume the feasible space and chain hypotheses of the stationary product form, and **constant busy rate** $\mu_i$ at each FCFS station. Write $b_{ir}=1/\mu_i$ there, and let $b_{ir}$ be the mean class-$r$ service requirement at any other station. With $v_{ir}$ the absolute visit rates, put $\rho_i=\sum_r v_{ir}b_{ir}$. Assume $\rho_i<1$ at every FCFS, processor-sharing and preemptive-resume LCFS station. An infinite-server station needs only $\rho_i<\infty$.

In equilibrium the station totals $N_i$ at a fixed time are independent. For $k=0,1,\ldots$ their laws are

$$
\Pr(N_i=k)=
\begin{cases}
(1-\rho_i)\rho_i^k, & \text{FCFS, processor sharing, or preemptive-resume LCFS},\\[3pt]
e^{-\rho_i}\rho_i^k/k!, & \text{infinite server}.
\end{cases}
$$

## Proof sketch

Summing the class-count weights at a fixed total $k$ gives $\rho_i^k$ at the three shared-server types and $\rho_i^k/k!$ at an infinite-server station. With no closed population to conserve, the sum over all station totals factors into one sum per station. These sums are the geometric and exponential series, respectively.

## Depends on

- [Multiclass traffic equations for BCMP routing](bcmp-multiclass-traffic-equations.md)
- [Class-count stationary distribution in a BCMP network](bcmp-class-count-product-form.md)
- [Stationary product form for open, closed, and mixed BCMP networks](bcmp-stationary-product-form.md)

## Proof depends on

- [Class-count stationary distribution in a BCMP network](bcmp-class-count-product-form.md)
- [Normalization of the geometric law](../../distributions/discrete/geometric-distribution/has-sum-geometric-trials-pmf.md)

## Sources

- F. Baskett, K. M. Chandy, R. R. Muntz and F. G. Palacios, [“Open, Closed, and Mixed Networks of Queues with Different Classes of Customers”](https://www.di.ens.fr/~busic/mar/projets/p248-baskett), *Journal of the ACM* 22 (1975), 248–260, §4.2, pp. 255–256 (normalization and the marginal laws for open systems with state-independent arrivals).
- O. J. Boxma, [*Stochastic Performance Modelling*](https://www.win.tue.nl/~iadan/2WB60/lecturenotes.pdf), Eindhoven University of Technology, January 5, 2017, §7.5, equation (7.9), and §7.7, pp. 60–61 (the one-class background).
