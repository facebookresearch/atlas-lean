# Injective hull of a module

Let $R$ be a ring and $M$ an $R$-module. An injective map $M \to E$ is an *injective hull* of $M$
if $E$ is an injective $R$-module and the inclusion is essential: every nonzero submodule of $E$
meets the image of $M$ nontrivially.

## Depends on

- [Essential extension of modules](essential-extension.md)

## Expansion


The essential-extension link explains the condition on the inclusion. The only remaining prerequisite is a definition of injective modules, to be linked under Depends on.

## Remarks

- Every module has an injective hull, and any two injective hulls of $M$ are isomorphic by an isomorphism
  compatible with the maps from $M$ (Stacks Lemmas 47.5.2 and 47.5.3).
- Over a complete Noetherian local ring $(R, \mathfrak m, \kappa)$ the injective hull $E$ of the residue field
  $\kappa$ is the module that defines [Matlis duality](matlis-duality.md) (Stacks Proposition 47.7.8).

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 47.2 (Essential surjections and injections), Definition 47.2.1,
  <https://stacks.math.columbia.edu/tag/08XI>.
- The Stacks Project, version a04446e (28 July 2026), Section 47.5 (Injective hulls), Definition 47.5.1 and Lemmas 47.5.2 and
  47.5.3, <https://stacks.math.columbia.edu/tag/08Y1>.
- The Stacks Project, version a04446e (28 July 2026), Section 47.7 (Injective hull of the residue field), Proposition 47.7.8, <https://stacks.math.columbia.edu/tag/08Z9>.
