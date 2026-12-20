# Gluing two weak solutions over a common initial value and Brownian motion

Let $W=C([0,\infty),\mathbb R)$ carry the Borel $\sigma$-algebra for uniform convergence on compact intervals. For Borel functions $b,\sigma:\mathbb R\to\mathbb R$, consider

$$
dX_t=b(X_t)\,dt+\sigma(X_t)\,dB_t.
$$

Pathwise uniqueness, a hypothesis of the [Yamada–Watanabe theorem](yamada-watanabe-theorem-weak-existence-pathwise.md), means that any two [weak solutions](weak-solution-of-a-scalar-ito-equation.md) on the same filtered space with the same Brownian motion and almost surely equal initial values are indistinguishable. It is not assumed here.

Let $(X^i,B^i)$ on $(\Omega_i,\mathcal A_i,P_i,(\mathcal F^i_t))$, $i=1,2$, be weak solutions of this equation. Suppose $(X^1_0,B^1)$ and $(X^2_0,B^2)$ have the same law $\nu$ on $\mathbb R\times W$. Let $Q_i(x_0,w;dy)$ be a [regular conditional distribution](../../foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md) of the whole path $X^i$ given $(X^i_0,B^i)$.

On $\hat\Omega=W\times W\times\mathbb R\times W$ with coordinates $(y_1,y_2,x_0,w)$, define

$$
\hat P(dy_1,dy_2,dx_0,dw)=Q_1(x_0,w;dy_1)\,Q_2(x_0,w;dy_2)\,\nu(dx_0,dw).
$$

Complete this probability space and let $(\hat{\mathcal F}_t)$ be the usual augmentation of $\mathcal G_t=\sigma(x_0,y_1(s),y_2(s),w(s):0\le s\le t)$. Thus $\hat{\mathcal F}_t=\bigcap_{u>t}\sigma(\mathcal G_u\cup\mathcal N)$, where $\mathcal N$ consists of all subsets of $\hat P$-null Borel sets.

Then under $\hat P$:

- $w$ is a standard Brownian motion relative to $(\hat{\mathcal F}_t)$;
- $y_1(0)=y_2(0)=x_0$ almost surely, and for each $i$ the law of $(y_i,w)$ is the law of $(X^i,B^i)$ under $P_i$;
- both $(y_1,w)$ and $(y_2,w)$ are weak solutions for this same filtration, driven by the same $w$.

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

## Proof depends on

- [Weak solutions persist under the usual augmentation](weak-solutions-under-usual-augmentation.md)
- [Existence of regular conditional distributions](../../foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/exists-regular-conditional-distribution.md)
- [Product integral as an iterated integral](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md)
- [Brownian increments in the glued filtration](brownian-increments-in-the-glued-filtration.md)
- [Transfer of the joint law of the state and the Itô equation terms](joint-law-of-state-and-ito-equation-terms.md)

## Sources

- M. Barczy, Z. Li and G. Pap, *Yamada–Watanabe results for stochastic differential equations with jumps*, International Journal of Stochastic Analysis (2015), article 460472. Numbering follows [arXiv:1312.4485v3](https://arxiv.org/abs/1312.4485v3), Definition 3.5 and the proof of Theorem 1.1, §4, (4.2)–(4.7) through the verification of (D4) and equality of the initial values before (4.8), pp. 11–16. Here $d=r=1$ with no jump input, and $y_i$ denotes the full solution path, written $x+y^{(i)}$ there.
- E. Theewis, *The Yamada–Watanabe–Engelbert theorem for SPDEs in Banach spaces*, Electronic Journal of Probability (2026). Numbering follows [arXiv:2502.00189v4](https://arxiv.org/abs/2502.00189v4), Definition 2.5 with conditions (1) and (4), Remark 3.2 (arbitrary input filtrations), Corollary 1.5, Lemmas 3.12–3.13 and the proof of Theorem 3.1, Steps 1–3, especially (II) on p. 28 (joint filtration with the full solution paths).
- T. Yamada and S. Watanabe, *On the uniqueness of solutions of stochastic differential equations*, J. Math. Kyoto Univ. 11 (1971), 155–167, construction in the main theorem.
- N. Ikeda and S. Watanabe, *Stochastic Differential Equations and Diffusion Processes*, 2nd ed., North-Holland, 1989, <https://books.google.com/books?id=QZbOBQAAQBAJ>, exposition (topic).
- Wikipedia contributors, *Yamada–Watanabe theorem*, <https://en.wikipedia.org/wiki/Yamada%E2%80%93Watanabe_theorem>, Setting and Basic terminology.
