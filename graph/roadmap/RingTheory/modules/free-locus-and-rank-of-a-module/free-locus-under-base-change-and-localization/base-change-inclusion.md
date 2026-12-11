# Base change preserves freeness at primes lying over the free locus

Let $R$ be a commutative ring with identity and $M$ an $R$-module. For a commutative $R$-algebra $A$, let $\pi:\operatorname{Spec}A\to\operatorname{Spec}R$ send a prime to its contraction. Write $U_R(M)$ for the primes of $R$ where the localized module is free. Then

$$\pi^{-1}(U_R(M))\subseteq U_A(A\otimes_R M).$$

Thus if $M_{\pi(\mathfrak q)}$ is free over $R_{\pi(\mathfrak q)}$, then $(A\otimes_R M)_{\mathfrak q}$ is free over $A_{\mathfrak q}$. No flatness of $A$ or finiteness of $M$ is assumed.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (8.8), p. 49, and Corollary (8.11), p. 50, for extension of scalars and its tensor cancellation law. The inclusion between free loci is the pinned result, not the assertion of that corollary.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.comap_freeLocus_le](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Spectrum/Prime/FreeLocus.lean#L83 "Module.comap_freeLocus_le").
