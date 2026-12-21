# Completion at a finitely generated maximal ideal preserves the residue field

Let $(R,\mathfrak m)$ be a commutative local ring with $\mathfrak m$ finitely generated, and let $\iota:R\to\widehat R$ be its $\mathfrak m$-adic completion map. Denote the maximal ideal of the completed ring by $\mathfrak n$. The map of residue fields

$$R/\mathfrak m\longrightarrow \widehat R/\mathfrak n,\qquad a+\mathfrak m\longmapsto \iota(a)+\mathfrak n,$$

is bijective. It is the map induced by completion that is an isomorphism, not merely an unspecified isomorphism of the two fields.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), September 1, 2013, proof of Proposition (22.13), p. 133, where reduction of the completion modulo its completed maximal ideal gives the original residue field.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [AdicCompletion.residueField_map_bijective_of_fg](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AdicCompletion/LocalRing.lean#L130 "AdicCompletion.residueField_map_bijective_of_fg").
