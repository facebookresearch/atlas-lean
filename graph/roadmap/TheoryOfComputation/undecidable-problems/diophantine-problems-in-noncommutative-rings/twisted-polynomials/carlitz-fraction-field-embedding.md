# The Carlitz embedding of the rational function field

Let $q$ be a prime power, $A=\mathbb F_q[T]$, and $K$ a field with an $\mathbb F_q$-algebra map $\gamma:A\to K$. Let $\phi:A\to K\{\tau\}$ be the Carlitz module defined by $\phi(T)=\gamma(T)+\tau$. Write $K(\tau)$ for the left division ring of fractions of $K\{\tau\}$. There is a unique ring homomorphism $\widetilde\phi:\mathbb F_q(T)\to K(\tau)$ extending $\phi$ under the natural inclusion $K\{\tau\}\hookrightarrow K(\tau)$. It is injective and, for $f,g\in A$ with $g\ne0$, satisfies

$$
\widetilde\phi(f/g)=\phi(g)^{-1}\phi(f).
$$

## Depends on

- [The Carlitz module](carlitz-module.md)
- [Left Ore condition and skew field of fractions](../../../../Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/left-ore-condition-and-skew-fraction-field.md)

## Proof depends on

Injectivity of the Carlitz homomorphism on polynomials (Eggink, proof of Theorem 6.1.5).

## Expansion

Isolate the polynomial injectivity used to extend the map: for $f\in\mathbb F_q[T]$, $\phi(f)=0$ implies $f=0$. This is the prerequisite used before passing to fractions (Eggink, §6.2; thesis, Lemma 7.2.9).

## Sources

- A. Eggink, [*Hilbert’s Tenth Problem for some Noncommutative Rings*](https://arxiv.org/abs/2410.03485v1), arXiv:2410.03485v1, Definition 1.2.1, opening of §6.2 and first sentence of the proof of Theorem 6.2.6 (extension and injectivity).
- A. Eggink, [*Diophantine Maps*](https://studenttheses.uu.nl/handle/20.500.12932/47603), Utrecht University master’s thesis (2024), Definition 7.2.8 and Lemma 7.2.9 (unique extension and its formula).
