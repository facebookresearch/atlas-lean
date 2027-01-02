# The ring map to the henselization of a pair is flat

Let $A$ be a commutative ring with identity, $I$ any ideal of $A$, and $\eta:(A,I)\to(A^h,I^h)$ a henselization of the pair. The ring homomorphism $\eta:A\to A^h$ is flat: $A^h$ is flat as an $A$-module via $\eta$. Neither Noetherianity of $A$ nor finite generation of $I$ is required.

## Depends on

- [Maps of rings with chosen ideals](maps-of-pairs.md)
- [The universal property defining henselization along an ideal](universal-map-of-pairs.md)
- [Ideal criterion for flatness of a module over a commutative ring](../../modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/flatness-ideal-criterion.md)

## Proof depends on

- [Étale neighborhoods that preserve the quotient by the ideal](etale-neighborhoods.md)
- [The category of étale neighborhoods of the closed fibre is filtered](filtered-neighborhoods.md)
- [Constructing the henselization as a filtered colimit of rings](filtered-colimit-construction.md)
- [Étale algebra over a commutative ring](../../algebras-and-differentials/etale-unramified-and-quasi-finite-algebras/etale-algebra.md)
- [Étale ring maps and flatness](etale-ring-maps-and-flatness.md)
- [The ring of stage representatives in a filtered colimit](../../../Algebra/categories-of-algebraic-structures/rings-and-algebras/filtered-direct-limits-of-rings/ring-of-stage-representatives.md)
- [Stage representatives for filtered colimits of modules](filtered-colimit-of-modules.md)
- [Flatness under small filtered colimits over a fixed base](flatness-under-small-filtered-colimits-over-a-fixed-base.md)

## Expansion

- The underlying $A$-module of the filtered colimit ring is the colimit of the underlying $A$-modules of the étale neighborhoods.
- The canonical isomorphism over $A$ between the constructed henselization and the one given by $\eta$.

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [More on Algebra, Lemma 15.12.2 and proof](https://stacks.math.columbia.edu/tag/0AGU).
- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Algebra, properties of étale ring maps, flatness clause](https://stacks.math.columbia.edu/tag/00U2).
- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Algebra, directed colimits of flat modules are flat](https://stacks.math.columbia.edu/tag/05UT).
