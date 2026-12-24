# Brownian increments in the glued filtration

Let $W=C([0,\infty),\mathbb R)$ carry the Borel $\sigma$-algebra for locally uniform convergence. For $i=1,2$, let $(X^i,B^i)$ be [weak solutions](weak-solution-of-a-scalar-ito-equation.md) of the same scalar Itô equation with Borel coefficients $b,\sigma:\mathbb R\to\mathbb R$, on possibly different filtered probability spaces. Each filtration is right-continuous and its initial $\sigma$-algebra contains all subsets of null sets. Suppose $(X^i_0,B^i)$ have common law $\nu$ on $\mathbb R\times W$. Let $Q_i$ be regular conditional distributions of $X^i$ given $(X^i_0,B^i)$.

On $W^2\times\mathbb R\times W$, with coordinates $(y_1,y_2,x_0,w)$, take the probability measure

$$
\widehat P(dy_1,dy_2,dx_0,dw)
=Q_1(x_0,w;dy_1)\,Q_2(x_0,w;dy_2)\,\nu(dx_0,dw).
$$

Write $\mathcal N$ for all subsets of $\widehat P$-null Borel sets and put

$$
\mathcal G_s=\sigma(x_0,y_1(r),y_2(r),w(r):0\le r\le s),
\qquad \widehat{\mathcal F}_s=\bigcap_{u>s}\sigma(\mathcal G_u\cup\mathcal N).
$$

Under the completion of $\widehat P$, for every $0\le s<t$ the increment $w(t)-w(s)$ is independent of $\widehat{\mathcal F}_s$.

## Depends on

- [Weak solution of a scalar Itô equation](weak-solution-of-a-scalar-ito-equation.md)
- [Brownian motion relative to a filtration](../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Joint law on rectangles](../../distributions/distribution-functions/joint-law-of-two-random-variables/map-prod-mk-apply-prod.md)
- [Regular conditional distribution (kernel form)](../../foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Parallel composition at a pair of inputs](../../kernels/product-measures-from-parallel-kernels/parallel-composition-at-a-pair-of-inputs.md) for the product of $Q_1$ and $Q_2$ at $(z,z)$, where $z=(x_0,w)$
- [A probability measure composed with a Markov kernel](../../../MeasureTheory/optimal-transport/wasserstein-distances/bind.md) for the mixture over $\nu$ with the point mass $\delta_z$ retaining the common input
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Completion of a measure](../../../MeasureTheory/measures/completion-of-measures-and-null-measurable-sets/completed-measure.md)
- [Usual augmentation of a filtration](../../martingales/stopping-times-and-martingale-problems/martingales-and-martingale-problems-are-preserve.md)
- [Independent increments with respect to a filtration](../markov-properties-and-paths-of-brownian-motion/markov-property-of-processes-with-independent-in/bm-indep-increments.md)

## Proof depends on

- [Conditional law of the past of a weak solution](conditional-law-of-the-past-of-a-weak-solution.md)
- [Independent π-systems generate independent σ-algebras](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/pi-systems-and-independence/i-indep.md)
- [Dominated convergence](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Characteristic functions determine finite measures](../../characteristic-functions/characteristic-functions-of-finite-measures/inversion-formula/char-fun-determines-finite-measures.md)

## Sources

- M. Barczy, Z. Li and G. Pap, *Yamada–Watanabe results for stochastic differential equations with jumps*, International Journal of Stochastic Analysis (2015), article 460472. Numbering follows [arXiv:1312.4485v3](https://arxiv.org/abs/1312.4485v3), §4, (4.4)–(4.7), pp. 13–15, and Lemma A.5, (A.8), pp. 37–38. This is the Brownian part with no jumps, writing $y_i$ for the paper's $x+y^{(i)}$.
- T. G. Kurtz, *Weak and strong solutions of general stochastic models*, Electronic Communications in Probability 19 (2014), no. 58. Numbering follows [arXiv:1305.6747v2](https://arxiv.org/abs/1305.6747v2), Lemma 1.3 (p. 3), Definition 2.9 and Lemmas 2.11–2.12 (pp. 7–9), for joint compatibility under independent sampling given the common input.
- E. Theewis, *The Yamada–Watanabe–Engelbert theorem for SPDEs in Banach spaces*, Electronic Journal of Probability (2026). Numbering follows [arXiv:2502.00189v4](https://arxiv.org/abs/2502.00189v4), Corollary 1.5, (1.5)–(1.6), Lemmas 3.12–3.13 and Lemma B.1, for the full path coordinates, independence from the joint past and usual augmentation.
