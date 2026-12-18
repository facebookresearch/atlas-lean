# Surjectivity forces injectivity for self-maps of a Noetherian module

Let $M$ be a Noetherian left module over an associative ring $R$ with identity. If $u:M\to M$ is a surjective $R$-linear endomorphism, then $u$ is bijective. Equivalently, each $y\in M$ has exactly one preimage under $u$. No commutativity assumption on $R$ is needed.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Corollary (10.4), p. 61, for surjective endomorphisms of finitely generated modules over a commutative ring. The pinned result instead assumes that the module is Noetherian and allows noncommutative scalars.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [IsNoetherian.bijective_of_surjective_endomorphism](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Noetherian/Orzech.lean#L61 "IsNoetherian.bijective_of_surjective_endomorphism").
