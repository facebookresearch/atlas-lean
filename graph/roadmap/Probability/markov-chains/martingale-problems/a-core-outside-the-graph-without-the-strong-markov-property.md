# A core outside the graph does not give the strong Markov property

On $E=\mathbb R$ let $A$ consist of the pair $(\mathbf 1_{\{0\}},0)$ and of the pairs $\bigl(f,-\tfrac{q^2}2f\,\mathbf 1_{\mathbb R\setminus\{0\}}\bigr)$, where $q$ is rational and $f(y)=\cos(qy)$ or $f(y)=\sin(qy)$. Then:

1. for every $x\in\mathbb R$ the $(A,\delta_x)$ [martingale problem](martingale-problems-generic-definition.md) has exactly one solution law $\mathbb P_x$ on $C([0,\infty),\mathbb R)$: it is the law of Brownian motion started at $x$ if $x\ne0$, and the law of the constant path $0$ if $x=0$;
2. the pairs with a trigonometric first component, together with the pairs $(\max(1-n|y|,0),0)$ for $n\ge1$, are a [countable bounded-pointwise core](countable-bounded-pointwise-graph-core-for-marti.md) for $A$ whose first components are continuous, and it is not contained in $A$;
3. for $x\ne0$ and the first time $\tau$ at which the coordinate process $Y$ is $0$, the conditional law of $(Y_{\tau+t})_{t\ge0}$ given $\mathcal F_\tau$ under $\mathbb P_x$ is almost surely the law of Brownian motion started at $0$, and not $\mathbb P_{Y_\tau}=\mathbb P_0$.

So $(\mathbb P_x)_{x\in\mathbb R}$ is not a strong Markov family. In the theorem on [well-posed martingale problems and strong Markov families](well-posed-martingale-problems-yield-strong-mark.md) the assumption that the core is contained in $A$ cannot be dropped.

## Depends on

- [Martingale problems](martingale-problems-generic-definition.md)
- [A countable bounded-pointwise core of the graph suffices for a martingale problem](countable-bounded-pointwise-graph-core-for-marti.md)

## Proof depends on

- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md), for the time spent at $0$
- [Characteristic functions determine finite measures](../../characteristic-functions/characteristic-functions-of-finite-measures/inversion-formula/char-fun-determines-finite-measures.md), for uniqueness if $x\ne0$
- [Linear Brownian motion hits every level](../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/ae-exists-eq.md), for $\tau<\infty$
- [Strong Markov property of Brownian motion](../../stochastic-calculus/markov-properties-and-paths-of-brownian-motion/strong-markov-property-and-reflection-principle/strong-markov.md)

## Expansion

A good expansion proves first that a solution started at $x\ne0$ spends no time at $0$.

## Sources

- The example and its proof are derived here.
