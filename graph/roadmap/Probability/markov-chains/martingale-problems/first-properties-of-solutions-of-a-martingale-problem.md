# First properties of solutions of a martingale problem

Let $E$ be a metric space with its Borel $\sigma$-algebra, let $A$ be a set of pairs $(f, g)$ of bounded measurable functions $E \to \mathbb R$, and let $\mu$ be a probability measure on $E$. Let $X = (X_t)_{t \ge 0}$ be a process with values in $E$ on a probability space, with càdlàg paths or with continuous paths.

1. **The time integral.** Let $X$ be adapted to a filtration $(\mathcal F_t)$. For every $t \ge 0$ the map $(s, \omega) \mapsto X_s(\omega)$ on $[0, t] \times \Omega$ is measurable for the product of the Borel $\sigma$-algebra and $\mathcal F_t$. So for every bounded measurable $g \colon E \to \mathbb R$ the integral $\int_0^t g(X_s)\,ds$ exists for every $\omega$. It is $\mathcal F_t$-measurable, continuous in $t$, and at most $t \sup |g|$ in absolute value.
2. **The filtration.** If $X$ solves the $(A, \mu)$ [martingale problem](martingale-problems-generic-definition.md) with respect to $(\mathcal F_t)$, then it solves it with respect to its natural filtration $\mathcal G_t = \sigma(X_s : s \le t)$, and with respect to every filtration $(\mathcal H_t)$ with $\mathcal G_t \subseteq \mathcal H_t \subseteq \mathcal F_t$ for all $t$.
3. **The law.** Let $X_0$ have the law $\mu$. Then $X$ solves the $(A, \mu)$ martingale problem with respect to some filtration if and only if

    $$
    \mathbb E\Bigl[\Bigl(f(X_t) - f(X_s) - \int_s^t g(X_u)\,du\Bigr) \prod_{i=1}^m h_i(X_{t_i})\Bigr] = 0
    $$

    for all $(f, g) \in A$, all $0 \le t_1 < \dots < t_m \le s < t$ with $m \ge 1$, and all bounded continuous $h_1, \dots, h_m \colon E \to \mathbb R$. This condition depends only on the finite-dimensional distributions of $X$.
4. **The Wright–Fisher case.** Let $E = [0, 1]$, let $L_\sigma$ be the [Wright–Fisher generator](../../../Biology/population-genetics/diffusion-theory/construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/generator.md), and let the paths of $X$ be continuous. For $f \in C^2([0, 1])$ and $x \in [0, 1]$ let $L_\sigma f(x)$ be the value for any extension of $f$ to a twice continuously differentiable function on $\mathbb R$. Extensions exist, and the value does not depend on the choice. If $X_0$ has the law $\mu$, then $X$ solves the martingale problem for the operator $L_\sigma$ on $C^2([0, 1])$ and the initial law $\mu$ if and only if it solves the [martingale problem for the Wright–Fisher diffusion](../../../Biology/population-genetics/diffusion-theory/fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md), with respect to the same filtration.

## Depends on

- [Martingale problems](martingale-problems-generic-definition.md)
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Natural filtration of a family of functions](../../stochastic-processes/filtrations/filtration-natural.md)
- [Martingale problem for the Wright–Fisher diffusion](../../../Biology/population-genetics/diffusion-theory/fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md)
- [Backward generator of the Wright–Fisher diffusion with selection](../../../Biology/population-genetics/diffusion-theory/construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/generator.md)

## Proof depends on

- [Pointwise limits of measurable functions are measurable](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable-of-tendsto-metrizable.md)
- [Measurability of a parameter-dependent kernel integral](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/measurable-kernel-integral.md)
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Tower property of conditional expectation](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/tower-property/tower-property.md)
- [Taking out what is known](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/cond-exp-mul-of-strongly-measurable-left.md)
- [Uniqueness of the conditional expectation](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/ae-eq-cond-exp-of-forall-set-integral-eq.md)
- [Dynkin's π–λ theorem](../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Adapted time Integral](../../stochastic-calculus/ordinary-integrals-of-progressive-processes/adapted-time-integral.md)

## Expansion

First compare the second and the third item with Chapter 4 of the cited book, beginning with its Section 3. A good expansion gives a page to each item. The first one approximates the path by step functions from the right; the third one passes from products of continuous functions to all events of the natural filtration by the $\pi$–$\lambda$ theorem.

## Related topics

- [Uniqueness of one-time marginals implies uniqueness of finite-dimensional distributions for martingale problems](from-one-time-marginal-uniqueness-to-fdd-uniquen.md)

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), <https://doi.org/10.1002/9780470316658>, Chapter 4 (martingale problems), for the second and the third item, which are standard facts of the theory (not read; unverified).
- The first item in this form, the fourth item and the proof of all four are derived here.
