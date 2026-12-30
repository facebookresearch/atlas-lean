# Circumscription and roles

The starting point is the [Circumscribed description logic knowledge bases](../circumscribed-description-logic-knowledge-bases.md) definition. For minimized roles, reduction from [Quadrant tiling is undecidable](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-is-undecidable.md) gives undecidability already in ALC when TBoxes are allowed, and in ALCI even with an empty TBox. The ALCI argument uses inverse roles and a spy point to make the ABox test the tiling inclusions. For fixed roles, the source instead reduces the [undecidable monadic second-order consequence problem](../../../../model-theory/undecidable-theories/monadic-second-order-theories/mso-consequence-with-one-binary-relation/undecidability-of-mso-consequence-binary.md) to instance checking, starting with Thomason's translation; the earlier universal-role argument and the plain-ALC construction are distinct steps in the paper.

When only concept names are minimized or fixed, instance checking, satisfiability and subsumption in ALCIO and ALCQO are decidable. Satisfiability is $\mathrm{NEXP}^{\mathrm{NP}}$-complete; the paper gives the dual bounds for instance checking and subsumption. For role-minimizing cKBs with an empty TBox, satisfiability is again $\mathrm{NEXP}^{\mathrm{NP}}$-complete for logics between ALC and ALCQO, and the reasoning problems remain decidable. The authors note that allowing even acyclic TBoxes gives undecidability in that range. Their introduction also describes reasoning with one fixed role name, an empty TBox, an empty preference relation and no minimized role names in ALC as outside the analytic hierarchy.

## Basic notions

- [ALCI concepts](alci-concepts.md)
- [Circumscribed knowledge bases over ALCI](circumscribed-knowledge-bases-over-alci.md)
- [Non-instance checking reduces to concept satisfiability in a cKB](non-instance-reduces-to-concept-satisfiability.md)
- [Frame consequence for ALC concepts](alc-frame-consequence.md)

## Minimized roles

- [The ALC tiling TBox for role-minimizing circumscription](alc-tiling-tbox-for-role-minimizing-circumscription.md)
- [Total successors with commuting squares give a map from the quadrant grid](commuting-successors-give-a-quadrant-grid-map.md)
- [Preferred models of the ALC tiling TBox that avoid D at an individual have commuting grid squares](tiling-tbox-preferred-models-have-commuting-squares.md)
- [Quadrant tiling reduces to non-instance checking in role-minimizing ALC](quadrant-tiling-reduces-to-role-minimizing-alc-non-instance.md)
- [Role-minimizing ALC concept satisfiability is undecidable](role-minimizing-alc-satisfiability.md)
- [Quadrant tiling reduces to non-instance checking in role-minimizing ALCI with empty TBox](quadrant-tiling-in-role-minimizing-alci.md)
- [Role-minimizing ALCI concept satisfiability with empty TBox is undecidable](role-minimizing-alci-satisfiability-empty-tbox.md)

## Fixed roles

- [Thomason’s translation of monadic second-order consequence](thomason-translation.md)
- [Truth under the one-role frame translation](truth-under-the-one-role-frame-translation.md)
- [Realizing a finite role signature inside one relation](realizing-a-finite-role-signature-inside-one-relation.md)
- [Frames of several roles that carry the monadic second-order theory of a binary relation](frames-carrying-a-monadic-second-order-theory.md)
- [ALC frame consequence reduces to role-fixing instance checking with the universal role](frame-consequence-with-the-universal-role.md)
- [ALC frame consequence on transitive expansions reduces to role-fixing instance checking](frame-consequence-with-two-fixed-roles.md)
- [Monadic second-order consequence reduces to role-fixing ALC instance checking](mso-consequence-to-role-fixing-instances.md)

## Sources

- P. A. Bonatti, C. Lutz and F. Wolter, [*The Complexity of Circumscription in Description Logic*](https://jair.org/index.php/jair/article/download/10620/25399), *Journal of Artificial Intelligence Research* 35 (2009), 717–773, doi:10.1613/jair.2763: the introduction (pp. 719–720), §2.2 (p. 726), Proposition 7 (p. 728), Theorems 10 and 15 and the paragraph after Theorem 10 (pp. 731–732, 739), §5 (pp. 745–747), §6 (pp. 747–754), Table 2 and §8 (p. 757), and Appendix C (pp. 767–769).
