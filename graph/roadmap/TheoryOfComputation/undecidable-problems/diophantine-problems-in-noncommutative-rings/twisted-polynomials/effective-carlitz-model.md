# The Carlitz module is an effective Diophantine map

Fix a prime power $q$, $A=\mathbb F_q[T]$, a field $K$ and an $\mathbb F_q$-algebra map $\gamma:A\to K$. Give $A$ the ring language with $T$ named and give $K\{\tau\}$ the ring language with both $\tau$ and $\gamma(T)$ named. The Carlitz homomorphism $\phi:A\to K\{\tau\}$ is injective and is an effective Diophantine map in these languages.

Explicitly, there is an algorithm that takes a finite system of equations in $n$ variables over the first language to a finite system over the second, with $n$ distinguished variables and possibly auxiliary variables. If $S\subseteq A^n$ is the solution set of the input, the projection of the output’s solution set onto its distinguished variables is exactly

$$
\{(\phi(x_1),\ldots,\phi(x_n)):(x_1,\ldots,x_n)\in S\}.
$$

## Depends on

- [The Carlitz module](carlitz-module.md)
- [Effective Diophantine maps between rings with named constants](effective-diophantine-map-of-rings.md)

## Proof depends on

- [The polynomial centralizer of the Carlitz generator](carlitz-polynomial-centralizer.md)

The finite-language criterion for an injective map to be effective Diophantine (Eggink, Theorem 5.0.6).

## Expansion

Separate the finite-language criterion of Eggink’s Theorem 5.0.6 as a proof prerequisite: it gives effectivity from explicit Diophantine descriptions of the image, the images of the constants and relations, and the graphs of the operations on the image.

## Sources

- A. Eggink, [*Hilbert’s Tenth Problem for some Noncommutative Rings*](https://arxiv.org/abs/2410.03485v1), arXiv:2410.03485v1, Definitions 5.0.1 and 5.0.3, Theorem 5.0.6 and Theorem 6.1.5.
- A. Eggink, [*Diophantine Maps*](https://studenttheses.uu.nl/handle/20.500.12932/47603), Utrecht University master’s thesis (2024), Definition 4.3.1 (effective translation), Theorem 4.3.4 and Theorem 7.1.5.
