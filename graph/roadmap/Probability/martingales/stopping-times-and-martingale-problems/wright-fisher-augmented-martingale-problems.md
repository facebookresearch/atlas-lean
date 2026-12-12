# Usual augmentation preserves the three Wright–Fisher martingale problems

Fix $0<T<\infty$ and a probability space $(\Omega,\mathcal A,P)$. On $[0,T]$ let $X$ solve one of the following problems with respect to its natural filtration $\mathcal F^X_t=\sigma(X_s:0\le s\le t)$:

- the selection-only problem on $[0,1]$ with real coefficient $\alpha$;
- the problem on $[0,1]$ with real selection coefficient $\alpha$ and two-way mutation rates $\theta_1,\theta_2\ge 0$;
- the problem on $\Delta_{K-1}=\{x\in[0,1]^K:\sum_i x_i=1\}$ with $K\ge 2$, real genic selection coefficients and a mutation rate matrix with nonnegative off-diagonal entries and zero row sums.

In each case every path stays in the stated space and is continuous. The process is adapted: each $X_t$ is $\mathcal F^X_t$-measurable (equivalently, strongly measurable for these separable metric state spaces). The tests are all ambient $C^2$ real-valued functions on $\mathbb R$ in the first two cases, and their $K$-dimensional counterparts restricted to the simplex in the third. For the corresponding generator $L$ the compensated process $M^f_t=f(X_t)-f(X_0)-\int_0^t (Lf)(X_s)\,ds$ is a martingale for every test $f$. A solution given for all $t\ge 0$ has these properties by [finite-horizon restriction](wright-fisher-finite-horizon-martingales.md).

Let $\mathcal N$ be the family of all subsets of sets $A\in\mathcal A$ with $P(A)=0$. These are the null sets of the completed **ambient** probability space, not just those arising from $\mathcal F^X_T$. Under the completed probability measure, the usual augmentation on this horizon is

$$\mathcal F^{X,\mathrm{aug}}_t=\bigcap_{t<u\le T}\bigl(\mathcal F^X_u\vee\sigma(\mathcal N)\bigr)\quad(0\le t<T),\qquad \mathcal F^{X,\mathrm{aug}}_T=\mathcal F^X_T\vee\sigma(\mathcal N).$$

Then $X$ solves the **same** martingale problem on $[0,T]$ for $\mathcal F^{X,\mathrm{aug}}$: the process, its initial law, generator and tests are unchanged, and each $M^f$ is a martingale for the enlarged filtration. The [general augmentation theorem](martingales-and-martingale-problems-are-preserve.md) applies because the interval and simplex test pairs are bounded and continuous on their respective state spaces. No right limit beyond $T$ is used.

## Remarks

For a closed subset $C$ of the state space, the [closed-set hitting-time theorem](../../markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md) gives a stopping time for the natural filtration and hence for its augmentation. On $[0,T]$ the hitting time is $T$ if the first hit occurs at $T$, but $+\infty$ if there is no hit by $T$.

## Depends on

- [Selection-only martingale problem](../../../Biology/population-genetics/diffusion-theory/fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md)
- [Selection and two-way mutation martingale problem](../../../Biology/population-genetics/diffusion-theory/wright-fisher-diffusion-with-mutation/two-way-mutation-and-selection-wright-fisher-mar.md)
- [Generator for the $K$-allele simplex problem](../../../Biology/population-genetics/diffusion-theory/wright-fisher-diffusion-with-selection-and-mutat/k-allele-wright-fisher-generator.md)
- [Martingale problems for a given initial law](../../markov-chains/martingale-problems/martingale-problems-generic-definition.md)
- [Filtrations and adapted processes](filtrations-and-stopping-times.md)

## Proof depends on

- [Preservation of a martingale problem by the usual augmentation](martingales-and-martingale-problems-are-preserve.md)

- [Bounded continuous test pairs on the interval](wright-fisher-interval-test-pairs.md)
- [Bounded continuous test pairs on the simplex](wright-fisher-simplex-test-pairs.md)
- [Restriction of the Wright–Fisher test martingales to a finite horizon](wright-fisher-finite-horizon-martingales.md)

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), [Chapter 2, §2, Remark 2.14, and Chapter 4, §3, pp. 173–174](https://doi.org/10.1002/9780470316658): passage to the right-limit filtration for right-continuous martingales and the martingale problem for test pairs.
- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Springer (1991), [Chapter 1](https://doi.org/10.1007/978-1-4612-0949-2), on martingales and augmentation of filtrations.
