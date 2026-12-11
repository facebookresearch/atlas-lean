# The supremum of the random walk is a stationary law of Lindley's recursion

Let $X_1,X_2,\ldots$ be i.i.d. real random variables on a probability space, with the Borel σ-algebra on $\mathbb R$. Put $S_0=0$, $S_k=X_1+\cdots+X_k$ for $k\ge1$, and $M_\infty=\sup_{k\ge0}S_k$, with $M_\infty=+\infty$ on outcomes where the partial sums are unbounded above. Assume $M_\infty$ is finite almost surely, and use the real-valued version that replaces $+\infty$ by zero when taking its law. If $W$ has the law of $M_\infty$ and $X$ is independent of $W$ with the law of $X_1$, then

$$
\operatorname{Law}\bigl(\max\{0,W+X\}\bigr)=\operatorname{Law}(M_\infty).
$$

This law is stationary for Lindley's recursion $W_{n+1}=\max(0,W_n+X_{n+1})$: when $W_0$ has this law and is independent of the increment sequence, every $W_n$ has the same law. The claim is invariance only, not uniqueness or convergence from another initial law.

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Law of a random element](../../foundations/probability-measures/probability-measure-map.md)
- [Independence of σ-fields, random variables and events](../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Sum over a finite set](../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- [Partial sums of a random walk](../../random-walks/drift-and-oscillation-of-random-walks/random-walk-partial-sum.md)

## Proof depends on

- [First-step decomposition of the random-walk supremum](first-step-decomposition-of-the-random-walk-supremum.md)
- [Joint law of a finite independent family of random variables](../../foundations/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md)
- [Grouping independent σ-algebras into disjoint blocks](../../foundations/independent-events-and-random-variables/i-indep-bi-sup-of-pairwise-disjoint.md): the past used to compute $W_n$ and the next increment.

## Background

- [Lindley's recursion and the maximum of the random walk](lindley-recursion-and-the-maximum-of-the-reversed-walk.md) gives the finite-time maximum representation when the recursion starts empty. The [finite-horizon reflected walk maximum law](../../random-walks/ident-distrib-endpoint-prefix-max.md) states the corresponding equality in distribution.
- [Stationary workload for stationary ergodic increments](loynes-stationary-workload-for-ergodic-increments.md) is the separate two-sided construction with dependent increments. It is not the independent-increment fixed point above.

## Sources

- P. R. Jelenković and M. Olvera-Cravioto, [*Maximums on trees*](https://doi.org/10.1016/j.spa.2014.09.004), *Stochastic Processes and their Applications* 125(1) (2015), 217–232, [authors' version](https://www.ee.columbia.edu/~predrag/mypub/MaxWBP_10Sep14.pdf). §1, Eqs. (2)–(3) and the identification of the single-branch zero-barrier case as Lindley's equation, pp. 2–3; §3, Eqs. (6)–(9) and the paragraph before Lemma 3.1, pp. 6–7, for the supremum as a solution in distribution with an independent fresh weight. Finiteness is assumed here, not obtained from that lemma's moment assumptions.
- W. Feller, [*An Introduction to Probability Theory and Its Applications*, Vol. II](https://archive.org/details/in.ernet.dli.2015.141085), first edition, second corrected printing, Wiley (1966), Ch. VI, §9, Definition 1, (9.1), p. 194, for the recursion, and the theorem and (9.5), p. 197, for the finite-time law; Ch. XII, §3a, example (c), (3.15)–(3.17), p. 385, gives the distribution equation in the density/negative-mean case.
- O. Boxma, O. Kella and M. Mandjes, [*On fluctuation-theoretic decompositions via Lindley-type recursions*](https://doi.org/10.1016/j.spa.2023.09.004), *Stochastic Processes and their Applications* 165 (2023), 316–336, §3, (15)–(16), p. 321, for the finite-time recursion and maximum representation.
- L. Györfi and G. Morvai, *Queueing for ergodic arrivals and services*, in *Limit Theorems in Probability and Statistics*, Vol. II (2002), 127–141, [author copy](https://math.bme.hu/~morvai/publications/papers/GyorfiMorvai2002ARX.pdf), §2.1, Theorem 1, proof Steps 1–2, pp. 2–3 of the author copy, for the distinct stationary ergodic construction under a negative-mean assumption.
