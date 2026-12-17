# Klin–Nachyła: whether a mixed GSOS specification induces a distributive law is undecidable

GSOS laws and their duals, coGSOS laws, both induce distributive laws of a monad over a comonad, and both are special cases of a common type of natural transformation; but for that common type, inducing a distributive law is undecidable even for concrete rule sets.

Let $\Sigma$ be a signature functor with free monad $\Sigma^*$ and $B$ a behaviour functor with cofree comonad $B^\infty$ on sets. A *biGSOS law* is a natural transformation $\rho \colon \Sigma B^\infty \Rightarrow B\Sigma^*$. [GSOS laws](gsos-rules-as-natural-transformations.md) and coGSOS laws give biGSOS laws by composing with the evident injections and projections. A distributive law $\lambda \colon \Sigma^* B^\infty \Rightarrow B^\infty \Sigma^*$ *extends* $\rho$ if it agrees with $\rho$ on terms of depth one and behaviours of depth one; $\rho$ *induces* a distributive law if exactly one distributive law extends it. For stream systems ($BX = A \times X$) and for labelled transition systems ($BX = \mathcal{P}_\omega(A \times X)$), a rule specification is *mixed-GSOS* if every rule is a GSOS rule or a coGSOS rule and, for each operator, the rules defining it are all of one kind.

**Theorem (Klin and Nachyła).**

1. Every GSOS law and every coGSOS law induces a distributive law: exactly one distributive law extends its associated biGSOS law.
2. For stream systems, it is undecidable whether a given mixed-GSOS specification extends to a unique distributive law.
3. For labelled transition systems, $BX = \mathcal{P}_\omega(A \times X)$, the same problem is undecidable.

The undecidability results reduce the termination problem for queue machines. Small examples show both ways uniqueness can fail: with one constant and one unary operator on streams, a rule using lookahead can make every candidate law require a term $\tau$ with $\tau = q(\tau)$, so no distributive law extends the specification, while a slight change of the rule gives two different extending laws. Consequently the common generalization of GSOS and coGSOS does not yield a rule format that is complete for specifications mixing the two kinds of rules.

## Depends on

- [GSOS rules are natural transformations](gsos-rules-as-natural-transformations.md)
- [Abstract GSOS: universal semantics and bisimilarity as a congruence](abstract-gsos-bisimilarity-is-a-congruence.md)

## Proof depends on

- [GSOS rules are natural transformations](gsos-rules-as-natural-transformations.md)
- [Abstract GSOS: universal semantics and bisimilarity as a congruence](abstract-gsos-bisimilarity-is-a-congruence.md)

## Expansion

Needs pages for coGSOS laws, for free monads and cofree comonads on sets, and for distributive laws of a monad over a comonad (axioms of Definition 9 of the source). The two undecidability proofs go through queue machines (Theorem 19) and the encodings of Lemmas 21–23 and 26–28, which should be separate pages.

## Sources

- B. Klin and B. Nachyła, "Distributive laws and decidable properties of SOS specifications", EXPRESS/SOS 2014, *EPTCS* 160, 79–93, [doi:10.4204/EPTCS.160.8](https://doi.org/10.4204/EPTCS.160.8): Section 1 (GSOS and coGSOS laws), Section 3, Definitions 11–13 (biGSOS laws, mixed-GSOS specifications, extension), Examples 14 and 15 (no extension and non-unique extension), Lemma 16 and Theorem 17 (GSOS and coGSOS laws induce distributive laws), Section 4, Theorem 19 (queue machine termination), Section 5, Theorem 24 (streams) and Section 6, Theorem 29 (labelled transition systems).
