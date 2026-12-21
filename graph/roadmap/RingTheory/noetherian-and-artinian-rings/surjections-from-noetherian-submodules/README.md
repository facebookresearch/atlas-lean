# Surjections from submodules of Noetherian modules

Let $M$ be a Noetherian left module over an associative ring $R$ with identity. If $u:M\to M$ is a surjective $R$-linear endomorphism, then $u$ is bijective. Equivalently, each $y\in M$ has exactly one preimage under $u$. No commutativity assumption on $R$ is needed.

## Idea

A surjective endomorphism gives an ascending chain of kernels of its iterates. Stabilization of that chain in a Noetherian module rules out a nonzero first kernel.

Related reading: [A module is Noetherian iff every increasing chain of submodules stabilizes](../noetherian-acc.md), [Finitely generated modules over a Noetherian ring are Noetherian](../finitely-generated-module-noetherian.md), [A surjective endomorphism of a finite module is invertible](../../modules/nakayama-and-finite-modules/surjective-endomorphism.md), [Submodules inherit the Noetherian property](../noetherian-modules-and-rings-basics/submodules.md).

## Statements

- [Surjectivity forces injectivity for self-maps of a Noetherian module](endomorphism-onto-itself.md)
- [Surjections to a Noetherian module have zero kernel when the source also embeds there](two-maps-to-the-same-module.md) — separates the embedding hypothesis from the surjection being tested.
- [A surjection from a submodule onto its Noetherian ambient module](surjection-from-a-submodule.md) — applies the two-map test to an inclusion.
- [A Noetherian module cannot absorb a nonzero summand by an embedding](embedding-a-module-and-a-summand.md) — shows the obstruction to adding a direct summand in the Noetherian setting.
- [The Orzech property of a left-Noetherian ring](left-noetherian-rings.md) — specializes the module statement to the underlying left module of a ring.

## Sources

- D. Ž. Djoković, [*Epimorphisms of modules which must be isomorphisms*](https://doi.org/10.4153/CMB-1973-083-0), *Canadian Mathematical Bulletin* **16** (1973), no. 4, Definitions 1–2 and Theorem 1(ii),(iv) with its proof, pp. 513–514. The ring theorem concerns finitely generated left modules; the proof uses an ascending chain in the module.
- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Corollary (10.4), p. 61, for the commutative-ring result on surjective endomorphisms of finitely generated modules.
