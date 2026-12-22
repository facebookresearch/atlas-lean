# Maximal ideals and residue fields in completions

Let $R$ be a commutative local ring with finitely generated maximal ideal $\mathfrak m$. Let $\widehat R$ be its $\mathfrak m$-adic completion, with maximal ideal $\mathfrak n$. The completion map induces an isomorphism $R/\mathfrak m\to\widehat R/\mathfrak n$ on residue fields. This identifies each residue with the class of its image, not just with some element of an isomorphic field.

## Idea

The first residue of a compatible sequence of residues in the completion lies in $R/\mathfrak m$. Finite generation of $\mathfrak m$ identifies the kernel of this reduction with the extended maximal ideal. Thus passing to the residue field discards exactly the additional higher-precision data.

Related reading: [Adically complete modules](../adically-complete-module.md), [Residue field of a local ring](../../../local-rings-and-residue-fields/residue-field-local-ring.md), [Isomorphism of maximal ideal power quotients of a ring and its completion](../kernels-of-evaluation-maps-out-of-adic-completio/quotient-maximal-ideal-pow-alg-equiv.md), [The residue field map of a local homomorphism](../../../local-rings-and-residue-fields/induced-map-of-residue-fields.md), [The kernel of reduction for a finitely generated ideal of definition](../functoriality-of-adic-completions/kernel-of-reduction-for-a-finitely-generated-ideal.md).

## Statements

- [Completion at a finitely generated maximal ideal preserves the residue field](the-residue-map.md)
- [Completeness at a maximal ideal forces locality](complete-at-a-maximal-ideal.md) — explains the different situation in which the starting ring is already complete.
- [A maximal ideal above the ideal of completion stays maximal](extending-a-maximal-ideal.md) — addresses a maximal ideal containing the ideal of completion.
- [The completion of a local ring at its finitely generated maximal ideal is local](locality-of-the-completion.md) — establishes that the completed ring is local.
- [The completed local ring has the extended maximal ideal](which-ideal-is-maximal.md) — identifies its maximal ideal with the extension of the original one.
- [The map to the maximal-ideal completion reflects units](locality-of-the-map.md) — compares units under the completion homomorphism.
- [Completion preserves the minimal number of maximal-ideal generators](number-of-generators.md) — adds the Noetherian hypothesis to compare generator counts.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), September 1, 2013, Proposition (22.13), p. 133, for locality and the residue field after completion at a maximal ideal; Corollary (22.22)(2), p. 135, for extension of the completed ideal in the Noetherian case; and the solution of Exercise (22.14)(3), p. 234, for the generator count in a Noetherian local ring.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [local rings and adic completion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AdicCompletion/LocalRing.lean#L43-L157), for the hypotheses and conclusions of the seven comparisons.
