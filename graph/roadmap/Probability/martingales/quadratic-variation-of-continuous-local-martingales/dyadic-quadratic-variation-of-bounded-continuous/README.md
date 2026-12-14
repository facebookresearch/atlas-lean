# Dyadic quadratic variation of bounded continuous martingales

The second moment of the squared-increment sum is uniformly bounded over dyadic meshes. This estimate, orthogonality and Doob's inequality give convergence in mean square of the supremum error on each finite time interval.

- [Uniform second-moment bound for dyadic squared increments](dyadic-squared-increment-sum-second-moment.md)
- [Uniform $L^2$ convergence of dyadic squared-increment sums](uniform-l2-convergence-of-dyadic-squared-increment-sums.md)

For example, stop a standard Brownian motion $B$ at $\tau=\inf\{t:|B_t|\ge K\}$, where $K>0$. The stopped process is bounded by continuity. Its limiting quadratic variation is $t\wedge\tau$: apply [optional stopping](../../optional-stopping-theorem/stopped-value-ae-eq-cond-exp-of-le-of-co.md) to the square martingale $B_t^2-t$ at the bounded times $t\wedge\tau$, then use [uniqueness of the continuous quadratic variation](../quadratic-variation-process-m-for-continuous-loc.md).

## Sources

- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts in Mathematics 113, Springer (1991), <https://link.springer.com/book/10.1007/978-1-4612-0949-2>, Ch. 1, §1.5 (quadratic variation of continuous martingales).
