# Existence of a ring section of θ on B_dR^+

Let $K$, $C$ and $\theta \colon B_{\mathrm{dR}}^+ \to C$ be as in [The ring B_dR^+ is a complete discrete valuation ring with residue field C](b-dr-plus.md). There is a ring homomorphism $s \colon C \to B_{\mathrm{dR}}^+$ with $\theta(s(c)) = c$ for every $c \in C$. Such a section is not unique.

See also: [The embedding `ℚ̄_p → B_dR^+`](../../../fontaine-s-map-and-de-rham-period-rings/padic-alg-cl-to-bde-rham-plus.md).

## Depends on

- [The ring B_dR^+ is a complete discrete valuation ring with residue field C](b-dr-plus.md)

## Proof depends on

- [The ring B_dR^+ is a complete discrete valuation ring with residue field C](b-dr-plus.md),
  for the complete local ring containing $\mathbb{Q}$, its principal maximal ideal and
  its residue map.
- [Cohen structure theorem](../../../../../../../RingTheory/local-rings/adic-and-derived-completion/adic-completion/cohen-structure-theorem.md),
  for a subfield mapping isomorphically onto the residue field in equal characteristic zero.
- [Fontaine's map θ and its surjectivity](fontaine-s-map-theta.md), for the equivariance of
  $\theta$ under $G_K = \operatorname{Gal}(\bar K/K)$, and Fontaine, §§1.5.6–1.5.7, for the
  action on the completion.
- The absence of a $G_K$-equivariant ring section (Fontaine, Remark 1.5.8(a), p. 74).
- Mathlib's `MulAction.nontrivial_of_fixedPoints_ne_univ` for the action on ring sections
  given by $(g \cdot s)(c) = g(s(g^{-1}c))$, whose [fixed points](../../../../../../../GroupTheory/permutation-groups/group-actions/fixed-points-of-an-action.md)
  are the equivariant sections.

## Sources

- J.-M. Fontaine, [*Le corps des périodes p-adiques*](https://www.numdam.org/item/AST_1994__223__59_0/),
  Astérisque 223 (1994), Exposé II, §§0.1 and 1.3.3 (pp. 59, 66) for the field hypotheses,
  §§1.5.1–1.5.2 (p. 71) for the residue map, §§1.5.6–1.5.7 (pp. 73–74) for the Galois action,
  and Remark 1.5.8(a) (p. 74) for existence of a section and nonexistence of an equivariant one.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
  [`MulAction.nontrivial_of_fixedPoints_ne_univ`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/Basic.lean#L126 "MulAction.nontrivial_of_fixedPoints_ne_univ"),
  for the non-uniqueness criterion: a set on which a group acts with at least one nonfixed point has at least two elements.
- For context: J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26), archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>: §1.2.1, Theorem 1.23 with its proof (p. 9); §6.2.2, Proposition 6.19 (p. 143) (not read; unverified).
