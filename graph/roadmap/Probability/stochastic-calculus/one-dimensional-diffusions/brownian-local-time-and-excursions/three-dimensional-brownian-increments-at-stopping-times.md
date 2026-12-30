# Three-dimensional Brownian increments at stopping times

Let $W$ be three-dimensional Brownian motion started at any fixed $w\in\mathbb R^3$
on a probability space $(\Omega,\mathcal A,\mathbb P)$. Use its continuous paths and
the joint natural filtration $\mathcal G_t=\sigma(W_s:0\le s\le t)$.

Let $T$ be a stopping time for this filtration taking values in $[0,\infty]$, with
$\mathbb P(T < \infty)>0$. Write

$$
\mathcal G_T=\{A\in\mathcal A:A\cap\{T\le t\}\in\mathcal G_t
                   \text{ for every }t\ge0\}.
$$

Under $\mathbb P(\,\cdot\mid T < \infty)$, the path
$(W_{T+t}-W_T)_{t\ge0}$ is a standard three-dimensional Brownian motion
independent of $\mathcal G_T$. The path law is Borel for uniform convergence
on compact time intervals.

## Depends on

- [$d$-dimensional Brownian motion](../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/d-dimensional-brownian-motion.md)
- [Natural filtration of a process](../../markov-properties-and-paths-of-brownian-motion/blumenthal-zero-one-law/natural-filtration.md)
- [Filtrations and stopping times](../../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Independence of σ-fields, random variables and events](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Proof depends on

- [Strong Markov property of Brownian motion](../../markov-properties-and-paths-of-brownian-motion/strong-markov-property-and-reflection-principle/strong-markov.md)
- [Independent π-systems generate independent σ-algebras, for any index set](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/pi-systems-and-independence/i-indep.md)
- [Evaluations generate the Borel σ-algebra of continuous maps](../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/borel-sigma-algebra-of-continuous-maps.md)

## Expansion

Check independence from the joint past at deterministic times using the three
independent coordinates. Justify the passage from dyadic times to $T$ on
$\{T < \infty\}$. A joint stopping time need not be a stopping time for any
one coordinate.

## Sources

The joint stopping-time statement is derived here. The linked real Brownian
motion result supplies the one-dimensional case.
