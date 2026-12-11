# Wright–Fisher test martingales on a finite horizon

Let $X$ solve one of the following martingale problems for all $t\ge 0$ on a probability space $(\Omega,\mathcal A,P)$ with its natural filtration $\mathcal F^X_t=\sigma(X_s:0\le s\le t)$:

- on $E=[0,1]$, genic selection $\alpha\in\mathbb R$, either alone or with mutation rates $\theta_1,\theta_2\ge 0$, with tests given by $f\in C^2(\mathbb R,\mathbb R)$;
- on $E=\Delta_{K-1}$, the simplex of $K\ge 2$ allele frequencies, mutation given by a rate matrix $Q$ (nonnegative off-diagonal entries and zero row sums), and real genic selection coefficients $\sigma_i$, with tests given by restrictions of ambient $C^2$ functions on $\mathbb R^K$.

Here every path is continuous and stays in $E$ at every time, $X$ is adapted, and the compensated process for each test is a martingale. Write $L$ for the corresponding generator and $f$ also for its test restricted to $E$. For every $0<T<\infty$, restriction of $X$ and $\mathcal F^X$ to $[0,T]$ gives a solution with the same initial law. In particular, each

$$M^f_t=f(X_t)-f(X_0)-\int_0^t (Lf)(X_s)\,ds,\qquad 0\le t\le T,$$

is a continuous martingale on $[0,T]$. With $\|h\|_{\infty,E}=\sup_{x\in E}|h(x)|$, it satisfies the deterministic bound

$$|M^f_t|\le 2\|f\|_{\infty,E}+T\|Lf\|_{\infty,E}.$$

The martingale identity uses only pairs $0\le s\le t\le T$ from the original filtration. Both norms are finite for each test; continuity of the integrand along every path gives continuity of its time integral. No bound uniform over all tests or all horizons is asserted.

## Depends on

- [Selection-only martingale problem](../../../Biology/population-genetics/diffusion-theory/fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md)
- [Selection and two-way mutation martingale problem](../../../Biology/population-genetics/diffusion-theory/wright-fisher-diffusion-with-mutation/two-way-mutation-and-selection-wright-fisher-mar.md)
- [Generator on restrictions of ambient tests to the simplex](../../../Biology/population-genetics/diffusion-theory/wright-fisher-diffusion-with-selection-and-mutat/k-allele-wright-fisher-generator.md)
- [Martingale problems for an operator and an initial law](../../markov-chains/martingale-problems/martingale-problems-generic-definition.md)

## Proof depends on

- [Bounded continuous tests on the interval](wright-fisher-interval-test-pairs.md)
- [Bounded continuous tests on the simplex](wright-fisher-simplex-test-pairs.md)

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), [Chapter 4, §3, (3.1)–(3.2), pp. 173–174](https://doi.org/10.1002/9780470316658). Restriction retains the compensated process and its martingale identities; the bound is the integral estimate in (3.1) for bounded test pairs.
