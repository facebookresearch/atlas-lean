# Brattka–Miller–Nies theorem on randomness and differentiability

A real is computably random exactly when every computable nondecreasing function on the unit interval is differentiable at it, and Martin-Löf randomness is characterized in the same way by computable functions of bounded variation.

**Theorem (Brattka, Miller and Nies, 2016).** A real $z \in [0,1]$ is *computably random* if no computable martingale succeeds on its binary expansion, and a function $f : [0,1] \to \mathbb{R}$ is *computable* if it maps computable Cauchy names of reals uniformly to Cauchy names. Then: (i) $z$ is computably random if and only if every computable nondecreasing $f : [0,1] \to \mathbb{R}$ is differentiable at $z$; (ii) $z$ is Martin-Löf random if and only if every computable $f : [0,1] \to \mathbb{R}$ of bounded variation is differentiable at $z$.

## Expansion

For (i), a nondecreasing computable $f$ determines martingales on dyadic intervals via slopes $(f(b) - f(a))/(b - a)$; non-differentiability at $z$ produces oscillating or unbounded slopes along dyadic intervals containing $z$, which a computable martingale (or, after a porosity argument, a martingale on a shifted dyadic system) exploits. Conversely, from a computable martingale succeeding on $z$ one builds a computable nondecreasing function, its cumulative distribution, whose upper derivative at $z$ is infinite. For (ii), the Jordan decomposition of a computable function of bounded variation into the difference of two nondecreasing functions, with the variation function only lower semicomputable, leads to Martin-Löf tests (Demuth's theorem).

Key unstated prerequisites needed before this node is ready for formalization:

- Computable analysis of real functions and computable nondecreasing functions
- Computable randomness and martingales on dyadic intervals
- Jordan decomposition of functions of bounded variation and Demuth's theorem

## Depends on

- [Martin-Löf random binary sequences](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/normal-numbers/is-martin-lof-random.md)
- [Martingales, submartingales and supermartingales](../../../Probability/martingales/martingales-submartingales-and-supermartingales/martingale.md)

## Proof depends on

- [Martin-Löf random binary sequences](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/normal-numbers/is-martin-lof-random.md)
- [Martingales, submartingales and supermartingales](../../../Probability/martingales/martingales-submartingales-and-supermartingales/martingale.md)

## Sources

- V. Brattka, J. S. Miller and A. Nies, "Randomness and differentiability", *Transactions of the American Mathematical Society* 368 (2016), 581–605, [https://doi.org/10.1090/tran/6484](https://doi.org/10.1090/tran/6484) (characterizations of computable and Martin-Löf randomness by differentiability).
