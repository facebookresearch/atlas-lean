# Generalized Pareto distribution function

For real shape $\xi$ and scale $\beta>0$,
there is a nondecreasing right-continuous distribution function $H$ with limits zero and one
at the two infinities and values in $[0,1]$. It vanishes for $y<0$. For $y\ge0$ it equals
$1-\exp(-y/\beta)$ when $\xi=0$, and $1-(1+\xi y/\beta)^{-1/\xi}$ when $\xi\ne0$ and
$1+\xi y/\beta>0$. For $\xi<0$ it equals one on $[-\beta/\xi,\infty)$, including the endpoint.

## Expansion

Statement prerequisites:

- [Distribution functions](../../../convergence-of-measures/helly-s-selection-theorem/is-distribution-function.md)

## Sources

- *QRM Tutorial*, *Extreme value theory*, [§5.2.1, Definition 5.12, slide 21](https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=21).
- R. A. Davis, *Extreme Value Theory in Time Series Analysis*, Strasbourg (2008), [slide 15](https://irma.math.unistra.fr/~guillou/meeting/Davis1.pdf#page=7), for the excess model with a location and a scale.
