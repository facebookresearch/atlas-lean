# Markov transition semigroup of an SDE with additive noise

Let $n,m\ge 1$, let $b:\mathbb R^n\to\mathbb R^n$ be globally Lipschitz and let $\Sigma\in\mathbb R^{n\times m}$ be constant. On Wiener space let $W$ be the canonical standard $m$-dimensional Brownian motion, $\mathbb P$ its law and $(\mathcal F_t)$ its completed natural filtration. For $x\in\mathbb R^n$ let $X^x$ be the strong solution of

$$
dX^x_t=b(X^x_t)\,dt+\Sigma\,dW_t,\qquad X^x_0=x .
$$

The solutions are time-homogeneous Markov processes for $(\mathcal F_t)$ with common transition semigroup

$$
P_t(x,A)=\mathbb P(X^x_t\in A),\qquad t\ge 0,\quad A\subseteq\mathbb R^n\text{ Borel}.
$$

Here a transition semigroup consists of Borel probability kernels with $P_0(x,\cdot)=\delta_x$ and $P_{s+t}(x,A)=\int P_t(y,A)\,P_s(x,dy)$. For every bounded Borel function $h:\mathbb R^n\to\mathbb R$ and all $s,t\ge 0$,

$$
\mathbb E[h(X^x_{s+t})\mid\mathcal F_s]=(P_t h)(X^x_s)\quad\text{almost surely},
\qquad (P_t h)(y)=\int h(z)\,P_t(y,dz).
$$

## Depends on

- [Multidimensional Brownian motion](../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Strong solutions of multidimensional Lipschitz SDEs for arbitrary initial laws](lipschitz-sde-arbitrary-initial-law.md)
- [Conditional expectation given a σ-field](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Continuous solution flow for an SDE with additive noise](additive-noise-solution-flow.md)
- [Independent π-systems generate independent σ-algebras](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/pi-systems-and-independence/i-indep.md), for independence of the future increment path from the past.
- [Integration against the law of independent random variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/integral-comp-eq-integral-integral-of-in.md)

## Sources

- A. Eberle, [*Stochastic Analysis*](https://wt.iam.uni-bonn.de/fileadmin/WT/Inhalt/people/Andreas_Eberle/StoAn15/StochasticAnalysisComplete.pdf#page=453), University of Bonn lecture notes, February 20, 2016, §12.6, (12.6.1)–(12.6.3), pp. 446–447, and Corollary 12.23 and its proof, pp. 453–454, with constant diffusion coefficient. The time $s$ here is the conditioning time and $t$ the elapsed time.
