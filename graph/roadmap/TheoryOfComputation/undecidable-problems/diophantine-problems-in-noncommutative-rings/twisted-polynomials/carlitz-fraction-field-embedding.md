# The Carlitz embedding of the rational function field

Let $q$ be a prime power, $A=\mathbb F_q[T]$, and $K$ a field with an $\mathbb F_q$-algebra map $\gamma:A\to K$. Let $\phi:A\to K\{\tau\}$ be the Carlitz module defined by $\phi(T)=\gamma(T)+\tau$. Write $K(\tau)$ for the left division ring of fractions of $K\{\tau\}$. The Carlitz homomorphism extends to an injective ring homomorphism $\widetilde\phi:\mathbb F_q(T)\to K(\tau)$ whose restriction to $A$ is $\phi$, viewed in $K(\tau)$.

## Depends on

- [The Carlitz module](carlitz-module.md)
- [Left Ore condition and skew field of fractions](../../../../Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/left-ore-condition-and-skew-fraction-field.md)

## Proof depends on

Injectivity of the Carlitz homomorphism on polynomials (Eggink, proof of Theorem 6.1.5).

## Expansion

Isolate the polynomial injectivity used to extend the map: for $f\in\mathbb F_q[T]$, $\phi(f)=0$ implies $f=0$. The proof of Theorem 6.1.5 notes polynomial injectivity; §6.2 introduces the extension, whose injectivity is noted at the start of the proof of Theorem 6.2.6.

## Sources

- A. Eggink, [“Hilbert’s tenth problem for some noncommutative rings”](https://doi.org/10.1016/j.apal.2026.103745), *Annals of Pure and Applied Logic* 177 (2026), article 103745. Version read and numbered here: [arXiv:2410.03485v1](https://arxiv.org/abs/2410.03485v1), Definition 1.2.1, the opening paragraph of §6.2 (the extension) and the first sentence of the proof of Theorem 6.2.6 (its injectivity).
