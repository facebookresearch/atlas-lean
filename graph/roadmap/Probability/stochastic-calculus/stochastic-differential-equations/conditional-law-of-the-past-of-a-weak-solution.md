# Conditional law of the past of a weak solution

Write $W=C([0,\infty),\mathbb R)$ with its Borel $\sigma$-algebra for uniform convergence on compact intervals. Let $(X,B)$ be a [weak solution](weak-solution-of-a-scalar-ito-equation.md) with Borel coefficients $b,\sigma:\mathbb R\to\mathbb R$ on a filtered probability space satisfying the usual conditions: the filtration is right-continuous and its initial $\sigma$-algebra contains all subsets of null sets. Let $\nu$ be the law of $(X_0,B)$ and $Q(x,w;dy)$ a regular conditional distribution of $X$ given $(X_0,B)$.

Fix $t\ge0$ and write $w^t(s)=w(s\wedge t)$. There is a regular conditional distribution $Q_t$ of $X$ given $(X_0,B^t)$ such that for each event $A\in\sigma(y(s):0\le s\le t)$ on $W$, where $y$ denotes the path coordinate,

$$
Q(x,w;A)=Q_t(x,w^t;A)\qquad\text{for }\nu\text{-almost every }(x,w).
$$

Thus for each such $A$ the conditional probability has a version measurable for $\sigma(x,w(s):0\le s\le t)$ on $\mathbb R\times W$. The exceptional set may depend on $t$ and $A$.

## Depends on

- [Weak solution of a scalar Itô equation](weak-solution-of-a-scalar-ito-equation.md)
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Brownian motion relative to a filtration](../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Joint law on rectangles](../../distributions/distribution-functions/joint-law-of-two-random-variables/map-prod-mk-apply-prod.md)
- [Regular conditional distribution (kernel form)](../../foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)

## Proof depends on

- [Existence of regular conditional distributions](../../foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/exists-regular-conditional-distribution.md)
- [Independence of the centered future path from the present](../markov-properties-and-paths-of-brownian-motion/markov-property-of-processes-with-independent-in/indep-bm-centered-shift.md)
- [Uniqueness of the conditional expectation](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/ae-eq-cond-exp-of-forall-set-integral-eq.md)
- [Dynkin's π–λ theorem](../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)

## Expansion

For a deterministic initial value $X_0=x$ the identity has a proof by martingale representation, as in Yamada and Watanabe, Lemma 1. Fix $t$ and $A$ as above and write $I=\mathbf 1_A(X)$ and $H=Q_t(x,B^t;A)$. Let $T>t$ and let $g$ be a bounded Borel function on $W$. The [Brownian martingale representation theorem](../backward-stochastic-differential-equations/brownian-martingale-representation.md) on $[0,T]$ gives a constant $c$ and a square-integrable stochastic integral $M$ with respect to $B$, with an integrand adapted to the Brownian past, such that $g(B^T)=c+M_T$ almost surely. Since $B$ is a Brownian motion relative to the filtration of the solution, $M$ is a [martingale](../it-integral/martingale-ito-integral-of-is-progressiv.md) in that filtration too. The process $X$ is adapted, so $I$ is measurable at time $t$ in it, and so is $H$, which is a function of $B^t$. Both are bounded, and hence the increment $M_T-M_t$ has expectation zero against each of them. Moreover, $c+M_t$ is measurable for $\sigma(B_s:0\le s\le t)$ up to null sets, and $H$ is the conditional expectation of $I$ given this $\sigma$-algebra. Therefore

$$
\mathbb E[g(B^T)\,Q(x,B;A)]=\mathbb E[g(B^T)\,I]=\mathbb E[(c+M_t)\,I]=\mathbb E[(c+M_t)\,H]=\mathbb E[g(B^T)\,H].
$$

The events in $\sigma(B^T)$, $T>t$, form a π-system that generates $\sigma(B)$, so $Q(x,B;A)=H$ almost surely. Here $H$ is the version that is measurable for the Brownian past up to time $t$.

## Sources

- T. Yamada and S. Watanabe, *On the uniqueness of solutions of stochastic differential equations*, J. Math. Kyoto Univ. 11 (1971), 155–167, <https://doi.org/10.1215/kjm/1250523691>, Lemma 1 in the proof of Proposition 1, pp. 159–160 (not read; unverified), for a deterministic initial value and the argument in the expansion.
- M. Barczy, Z. Li and G. Pap, *Yamada–Watanabe results for stochastic differential equations with jumps*, International Journal of Stochastic Analysis (2015), article 460472. Numbering follows [arXiv:1312.4485v3](https://arxiv.org/abs/1312.4485v3), (2.1), (4.2)–(4.3) and Lemma 5.1, especially (5.1), pp. 17–21. The paper conditions the centered path $X-X_0$ and includes a jump input; here the solution coordinate is $X$ and there are no jumps.
- T. G. Kurtz, *Weak and strong solutions of general stochastic models*, Electronic Communications in Probability 19 (2014), no. 58. Numbering follows [arXiv:1305.6747v2](https://arxiv.org/abs/1305.6747v2), the Itô inputs and output on p. 2, Lemmas 2.4 and 2.12, equation (2.5) with the indicator of $A$ as the test function of the output.
- E. Theewis, *The Yamada–Watanabe–Engelbert theorem for SPDEs in Banach spaces*, Electronic Journal of Probability (2026). Numbering follows [arXiv:2502.00189v4](https://arxiv.org/abs/2502.00189v4), (3.18)–(3.21) and Lemma 3.12, pp. 25–26, for compatibility of the full solution path with the initial value and noise.
