# Scale and boundaries of logistic Brownian motion

Let $B$ be standard real Brownian motion starting at $0$. For $0<p<1$ set

$$X_t=\frac{1}{1+\exp(-B_t-\log(p/(1-p)))},\qquad t\ge0.$$

Then $X$ is a regular diffusion on $(0,1)$ starting at $p$: every interior
level can be reached from every other. Its increasing scale function
$S(x)=\log(x/(1-x))$ has limits $-\infty$ at $0$ and $+\infty$ at $1$.
Almost surely $X$ never hits either endpoint. Thus interior regularity
alone supplies neither the finite scale limits nor the accessibility
assumed in the [occupation formula](occupation-integral-before-exit.md).

## Depends on

- [Existence of Brownian motion](../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)
- [Scale function and exit probabilities on an interval](../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/scale-function-and-exit-probabilities-for-one-di.md)

## Proof depends on

- [Strong Markov property of Brownian motion](../markov-properties-and-paths-of-brownian-motion/strong-markov-property-and-reflection-principle/strong-markov.md)
- [Linear Brownian motion hits every level](../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/ae-exists-eq.md)
- [Which endpoint Brownian motion hits first](../markov-properties-and-paths-of-brownian-motion/brownian-interval-exit/interval-first-passage.md)

## Expansion

- Regularity of logistic Brownian motion on $(0,1)$.
- The logit scale and its infinite limits at both endpoints.
- Almost sure nonattainment of $0$ and $1$ at finite times.

## Sources

The scale convention is from the following reference. The assertions about
the logistic transform are derived here.

Source: [S. Karlin and H. M. Taylor, *A Second Course in Stochastic Processes* (Chapter 15)][karlinTaylor1981second] (not read; unverified).

[karlinTaylor1981second]: https://search.worldcat.org/search?q=Karlin+Taylor+A+Second+Course+in+Stochastic+Processes+1981
