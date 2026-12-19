# Structure theorem: an Artinian ring is a finite product of Artinian local rings

Let $R$ be a commutative ring with identity. Then $R$ is Artinian if and only if $R$ is isomorphic to a finite product $R_1 \times \cdots \times R_n$ of Artinian local rings, the empty product ($n = 0$) being the zero ring. If $R$ is Artinian, then the canonical ring homomorphism

$$
R \longrightarrow \prod_{\mathfrak p \in \operatorname{Spec} R} R_{\mathfrak p}, \qquad x \longmapsto (x/1)_{\mathfrak p},
$$

is an isomorphism, where $\operatorname{Spec} R$ is the set of prime ideals of $R$ and $R_{\mathfrak p}$ is the localization of $R$ at the multiplicative set $R \setminus \mathfrak p$.

## Remarks

- The Stacks Project phrases the second assertion as the equality of $R$ with the finite product of its localizations at its maximal ideals. See also [An Artinian ring has only finitely many prime ideals](artinian-finitely-many-primes.md) and [Every prime ideal of an Artinian ring is maximal](artinian-prime-maximal.md).

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Artinian ring](artinian-ring.md)
- [Local ring](../../local-rings/local-rings-and-residue-fields/local-ring.md)
- [Localization of a module at a multiplicatively closed subset](../../../Algebra/modules/module-localization.md)

## Proof depends on

- [A ring is Artinian iff it has finite length as a module over itself](artinian-iff-finite-length.md)
- [A commutative Artinian ring has finitely many maximal ideals](artinian-finitely-many-maximal.md)
- [The Jacobson radical of an Artinian ring is nilpotent](artinian-jacobson-radical-nilpotent.md)
- [Local decomposition for finitely many maximal ideals and a nil Jacobson radical](product-of-localizations-finitely-many-maximal.md)

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, version of September 1, 2013, Worldwide Center of Mathematics, open copy under the CC BY-NC-SA 3.0 license at <https://web.mit.edu/18.705/www/13Ed.pdf>, Corollary (19.17), p. 115, whose proof takes the isomorphism from the Jordan–Hölder theorem (19.3), p. 112. The rings here are commutative with identity; see (1.1), p. 1.
- The Stacks Project, version 58aa526, Lemma 10.53.6, last clause, <https://stacks.math.columbia.edu/tag/00JB>.
- Pinned Mathlib comparison for the product isomorphism only: [PrimeSpectrum.toPiLocalizationEquiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Spectrum/Prime/Topology.lean#L797 "PrimeSpectrum.toPiLocalizationEquiv") is the canonical algebra isomorphism with the product of the localizations at the prime ideals when the prime spectrum is discrete.
