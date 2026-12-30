# The normalization under (R₁) is an intersection of discrete valuation rings

Let $A$ be a universally catenary integral domain: $A$ is Noetherian, and in every finitely generated $A$-algebra saturated chains of primes between the same two primes have the same length. Let $K$ be its fraction field. Suppose that $A$ satisfies $(R_1)$: the localization $A_{\mathfrak p}$ is a valuation domain for every prime $\mathfrak p$ of height one. Then the integral closure $\overline A$ of $A$ in $K$ is

$$
\overline A=\bigcap_{\operatorname{ht}\mathfrak p=1}A_{\mathfrak p},
$$

the intersection over the primes of $A$ of height one, which is $K$ if there are none. Each of these localizations is a Noetherian valuation domain of dimension one, so it is a discrete valuation ring. No property of the ring $\overline A$ is used or claimed beyond this; it need not be a finite $A$-module.

## Depends on

- [Height of a prime ideal](../../../local-rings/krull-dimension/height-of-prime-ideal.md)
- [Normal domain](../normal-domain.md)
- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Valuation subrings of a field](../../../valuation-rings/discrete-valuation-rings/valuation-subring.md), for valuation domains
- [Discrete valuation rings](../../../valuation-rings/discrete-valuation-rings/discrete-valuation-ring.md)

## Proof depends on

- [Primes containing the generator of a simple extension inside the fraction field](primes-containing-the-generator-of-a-simple-extension.md)
- [Valuation rings are integrally closed](../../../valuation-rings/discrete-valuation-rings/valuation-ring-integrally-closed.md)
- [Equivalent conditions for a Noetherian local domain to be a DVR](../../../valuation-rings/discrete-valuation-rings/dimension-one-characterizations.md)
- [No subring lies strictly between a DVR and its fraction field](../../../valuation-rings/quotients-and-finite-algebras-of-dvrs/exists-algebra-map-eq-of-mem-subring-of.md)

## Expansion

A good expansion takes $x$ in the intersection that is not integral over $A$ and looks at a minimal prime of $A[x^{-1}]$ over $x^{-1}$.

## Sources

- The statement is derived here.
