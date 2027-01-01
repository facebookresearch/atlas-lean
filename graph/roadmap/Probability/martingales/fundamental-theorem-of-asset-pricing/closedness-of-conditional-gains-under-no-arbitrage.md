# Closedness of conditional one-period gains under no arbitrage

Let $(\Omega,\mathcal F,\mathbb P)$ be a probability space, $\mathcal G\subseteq\mathcal F$ a sub-$\sigma$-field and $\Delta S$ an $\mathcal F$-measurable random vector in $\mathbb R^d$. Assume *no arbitrage given $\mathcal G$*: every $\mathcal G$-measurable $\xi$ with values in $\mathbb R^d$ and $\xi\cdot\Delta S\ge0$ almost surely satisfies $\xi\cdot\Delta S=0$ almost surely. Let $L^0$ be the space of real random variables modulo null sets, with convergence in probability. Then the set

$$
K=\{\xi\cdot\Delta S-\eta:\ \xi\ \mathcal G\text{-measurable with values in }\mathbb R^d,\ \eta\ \mathcal F\text{-measurable},\ \eta\ge0\}
$$

is a closed convex cone in $L^0$, and $K\cap L^0_+=\{0\}$.

## Depends on

None.

## Proof depends on

- [Measurable random subsequences of random vectors with a finite lower limit](random-subsequences-of-bounded-random-vectors.md)
- [An almost everywhere convergent subsequence from convergence in measure](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/convergence-in-measure/almost-everywhere-subsequence-from-convergence-in-measure.md)

## Expansion

A good expansion starts by finding the number and the page of the closedness lemma in the source below. It then states, for a sequence $\xi_n\cdot\Delta S-\eta_n$ that
converges almost surely:

- the case $\liminf_n|\xi_n|<\infty$, by a convergent random subsequence of $\xi_n$;
- on the set where $|\xi_n|\to\infty$, a $\mathcal G$-measurable $\zeta$ with $|\zeta|=1$ and $\zeta\cdot\Delta S=0$;
- the reduction to $d-1$ assets on this set.

## Sources

The lemma is derived here. The reference is for this method of proof.

- Y. M. Kabanov and C. Stricker, "A teachers' note on no-arbitrage criteria", *Séminaire de Probabilités XXXV*, Lecture Notes in Mathematics 1755, Springer, 2001, pp. 149–152 (not read; unverified).
