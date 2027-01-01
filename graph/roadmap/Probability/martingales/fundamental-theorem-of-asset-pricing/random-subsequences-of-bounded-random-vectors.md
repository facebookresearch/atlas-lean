# Measurable random subsequences of random vectors with a finite lower limit

Let $(\Omega,\mathcal F,\mathbb P)$ be a probability space, $\mathcal G\subseteq\mathcal F$ a sub-$\sigma$-field, and $(\xi_n)_{n\ge1}$ a sequence of $\mathcal G$-measurable random vectors in $\mathbb R^d$ with $\liminf_n|\xi_n|<\infty$ almost surely. Then there are $\mathcal G$-measurable random variables $\tau_1<\tau_2<\cdots$ with values in $\mathbb N$ such that the random vectors $\xi_{\tau_k}$, given by $\xi_{\tau_k}(\omega)=\xi_{\tau_k(\omega)}(\omega)$, are $\mathcal G$-measurable and converge almost surely to a $\mathcal G$-measurable random vector.

## Depends on

None.

## Proof depends on

- A function on $\Omega\times\mathbb N$ that is measurable in $\omega$ for each $n$ is jointly measurable (Mathlib, `measurable_from_prod_countable_left`), and pairing measurable maps is measurable (Mathlib, `Measurable.prodMk`); this gives the $\mathcal G$-measurability of $\xi_\tau$ for a $\mathcal G$-measurable index $\tau$.
- The lower limit of a sequence of measurable functions with values in $[-\infty,\infty]$ is measurable (Mathlib, `Measurable.liminf`), and so is its real part $\eta\mapsto\eta.\mathrm{toReal}$, which agrees with $\eta$ where $\eta$ is finite (Mathlib, `measurable_ereal_toReal`). In the other direction, a measurable real function stays measurable when viewed in $[-\infty,\infty]$ (Mathlib, `Measurable.coe_real_ereal`), for the finite branch of $\zeta_n$ and for the real norms $|\xi_m|$ before their extended-real lower limit is taken.
- [Infima of sequences of measurable functions are measurable](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/i-inf.md): countable infima of measurable functions are measurable.
- [Suprema of sequences of measurable functions are measurable](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/i-sup.md): countable suprema of measurable functions are measurable.
- [Strict comparison of measurable maps](../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/small-ball-derivatives-of-radon-measures/measurable-strict-comparison.md): the set where one measurable function is below another is measurable; likewise for $\le$ (Mathlib, `measurableSet_le`).
- The least index satisfying a measurable condition that has a witness at every point is measurable (Mathlib, `measurable_find`); the condition used has both branches, the good-index test on $\Omega_0$ and only $n>\tau_{k-1}$ off $\Omega_0$.
- If $b>\liminf u$ then $u_n<b$ for infinitely many $n$, and if $b<\liminf u$ then $u_n>b$ for all large $n$ (Mathlib, `Filter.frequently_lt_of_liminf_lt`, `Filter.eventually_lt_of_lt_liminf`); a lower bound for all terms bounds the lower limit below, and a bound for infinitely many terms bounds it above (Mathlib, `Filter.le_liminf_of_le`, `Filter.liminf_le_of_frequently_le'`).
- A strictly increasing map of $\mathbb N$ tends to infinity, so a subsequence of a convergent sequence converges to the same limit (Mathlib, `StrictMono.tendsto_atTop`).
- $1/k\to0$ (Mathlib, `tendsto_one_div_atTop_nhds_zero_nat`).
- Convergence and measurability of vectors in $\mathbb R^d$ are coordinatewise (Mathlib, `tendsto_pi_nhds`, `measurable_pi_iff`); the coordinate maps and the norm are measurable (Mathlib, `measurable_pi_apply`, `measurable_norm`), and $|x_i|\le|x|$ (Mathlib, `PiLp.norm_apply_le`).
- [Pasting two measurable maps on a measurable set](../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/small-ball-derivatives-of-radon-measures/measurable-piecewise-function.md): pasting two measurable maps along a measurable set gives a measurable map (Mathlib, `Measurable.piecewise`).

## Expansion

- Check the statement against Y. M. Kabanov and C. Stricker, *A teachers' note on no-arbitrage criteria* (2001), Lemma 2.

## Related results

- [Convergent random subsequences](../../../Economics/asset-pricing-and-financial-risk/portfolio-arbitrage-and-execution/utility-maximization/one-step-and-dynamic-programming-lemmas/convergent-random-subsequences.md): a form with a real parameter

## Sources

The lemma is derived here. The reference is for the lemma on random subsequences.

- Y. M. Kabanov and C. Stricker, "A teachers' note on no-arbitrage criteria", *Séminaire de Probabilités XXXV*, Lecture Notes in Mathematics 1755, Springer, 2001, pp. 149–152, Lemma 2 (not read; unverified).
