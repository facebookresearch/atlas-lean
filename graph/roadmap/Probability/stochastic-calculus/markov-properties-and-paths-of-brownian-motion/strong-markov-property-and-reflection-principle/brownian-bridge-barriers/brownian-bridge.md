# Brownian bridge from x to y

Let $W$ be standard real Brownian motion with measurable coordinates, every path continuous and $W_0=0$ everywhere. Fix $x\in\mathbb R$ and $T>0$. On $[0,T]$, $U_t=x+W_t$ and, for each $y\in\mathbb R$, $B^y_t=x+(t/T)(y-x)+W_t-(t/T)W_T$ are measurable random elements of $C[0,T]$. Each $B^y$ is Gaussian, with $B^y_0=x$ and $B^y_T=y$ on every path. Its law $Q_y$ depends weakly continuously on $y$. The kernel $y\mapsto Q_y$ is a regular conditional law of $U$ given $U_T$; every weakly continuous probability-law version agrees with $Q_y$ at every $y$.

## Remarks

The source's claims beyond the statement above. K. Siegrist, “The General Brownian Bridge”, with $Z$ the standard bridge: $X_t = (1 - t) a + t b + Z_t$ for $t \in [0, 1]$.

## Expansion

Statement prerequisites:

- [Existence of Brownian motion](../../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)
- [Regular conditional distribution (kernel form)](../../../../foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)

Proof prerequisites:

- [Existence of Brownian motion](../../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)
- [Regular conditional distribution (kernel form)](../../../../foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)

## Sources

- K. Siegrist, [The Brownian Bridge](https://www.randomservices.org/random/brown/Bridge.html), “Definition and Constructions” and “The General Brownian Bridge” (standard and arbitrary endpoints on $[0,1]$). Translation and scaling give the endpoints and horizon used here.
- M. Giles, [Module 4: Monte Carlo path simulation](https://people.maths.ox.ac.uk/gilesm/mc/module_4/module_4_1.pdf), pp. 28–34 (conditioned Gaussian increments and barrier crossing), 35–36 (product over time steps).
