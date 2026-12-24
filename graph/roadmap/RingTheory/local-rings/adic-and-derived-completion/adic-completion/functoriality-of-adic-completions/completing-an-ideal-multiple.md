# Completion of a multiple of a finite module by a second ideal

Let $I,J$ be ideals in a commutative Noetherian ring $R$ with identity and let $M$ be a finitely generated $R$-module. Use $I$, not $J$, to form every completion. Inside $\widehat M$, identify $\widehat{JM}$ with its image under the completed inclusion and $\widehat J$ with its image in $\widehat R$. Then

$$
\widehat{JM}=J\widehat M=\widehat J\,\widehat M.
$$

The middle expression uses scalars from $R$ and the last uses scalars from $\widehat R$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Module over a semiring](../../../../../Algebra/modules/module.md)
- [Noetherian ring](../../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Finitely generated module](../../../../modules/finitely-generated-module.md)
- [The adic completion of a module as compatible residues](completed-module-as-compatible-residues.md)
- [The map on completions induced by a linear map](completion-of-a-linear-map.md)
- [Submodule](../../../../../Algebra/modules/submodule.md)

## Proof depends on

- [Completion preserves an injection into a finite module over a Noetherian ring](completed-injection-into-a-finite-module.md)
- [Range of a linear map as a subspace of its target](../../../../../Algebra/modules/range-linear-map.md)
- [Adic completion of a finite module by extension of scalars](../artin-rees-and-krull-intersection/completion-by-extension-of-scalars.md)

## Expansion

The proof identifies completion of the two finite modules with extension of scalars and computes the image of the tensored inclusion (Altman–Kleiman, proof of (22.22)(1), p. 135, using (22.20)).

- Prove that, for any ring $R$, ideals $I$ and $J$ and module $M$, with completions taken $I$-adically, the inclusion $JM\to M$ gives a commutative square whose top row is $\widehat R\otimes_R JM\to\widehat R\otimes_R M$, whose bottom row is the completed inclusion $\widehat{JM}\to\widehat M$, and whose columns are the natural maps (stated without proof in Altman and Kleiman, 2013, proof of Corollary (22.22)(1), p. 135).
- Prove that the image of the top row is $J(\widehat R\otimes_R M)$ (stated without proof in Altman and Kleiman, 2013, proof of Corollary (22.22)(1), p. 135).
- Prove that, for $R$ Noetherian and $M$ finitely generated, both columns are isomorphisms ([Adic completion of a finite module by extension of scalars](../artin-rees-and-krull-intersection/completion-by-extension-of-scalars.md)).
- Prove that, for $R$ Noetherian and $M$ finitely generated, the bottom row is injective ([Completion preserves an injection into a finite module over a Noetherian ring](completed-injection-into-a-finite-module.md)).
- Prove that, for $R$ Noetherian, $\widehat J=J\widehat R$ (Altman and Kleiman, 2013, proof of Corollary (22.22)(1), p. 135).

## Related results

- [Adic completion of a finite module by extension of scalars](https://github.com/facebookresearch/atlas-lean/blob/3f4a43c97b360db039ec26f1b8b809de026c8d08/graph/roadmap/RingTheory/local-rings/adic-completion/artin-rees-and-krull-intersection/completion-by-extension-of-scalars.md)

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Corollary (22.22)(1) and proof, p. 135, with its two independently chosen ideals.
