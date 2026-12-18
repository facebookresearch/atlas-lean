# Strong normalization of NBI

This node covers strong normalization and subject reduction for the full propositional [natural deduction system NBI](../natural-deduction-for-bi.md) with all its connectives ($\mathrm{I}, \ast, \mathrel{-\!\!\ast}, \top, \bot, \wedge, \to, \vee$) and commuting conversions.

O'Hearn and Pym state that NBI is strongly normalizing with respect to the evident reductions and commuting conversions and has the subject reduction property (Section 2, Proposition 2, p. 5 of the author copy), without writing out the proof-term assignment or reduction rules in that paper and referring to Pym's monograph; Pym's 2022 errata describe that 2002 monograph as of historical interest only (abstract, p. 1). For the implication-only fragment ($\to$ and $\mathrel{-\!\!\ast}$), O'Hearn defines the [basic bunched $\lambda$-calculus](bunched-lambda-calculus-alpha-lambda.md) and proves [subject reduction](subject-reduction-for-alpha-lambda.md) and [strong normalization](strong-normalization-for-alpha-lambda.md) for $\beta$- and $\eta$-reductions (Section 3.1, pp. 8-9; Section 4.1, Propositions 4 and 5, pp. 15-16 of the author copy). For the $\bot$-free bunched polymorphic calculus $\alpha 2\lambda 2$ (with $\top, \mathrm{I}, \wedge, \ast, \to, \mathrel{-\!\!\ast}, \vee, \forall, \forall_\ast$), Collinson, Pym and Robinson give term formation rules and $\beta$-, $\eta$- and commuting-conversion ($\zeta$-) reductions and state subject reduction and strong normalization (Section 2, Figure 1, p. 7; Section 2.1, p. 10; Section 3, Theorems 1 and 2, pp. 15-16 of the author copy).

## Depends on

- [Formulas and bunches of BI](../formulas-and-bunches-of-bi.md)
- [Natural deduction for BI](../natural-deduction-for-bi.md)

## Proof depends on

None.

## Expansion

This node is still to expand. The implication-only fragment is covered by [The basic bunched lambda-calculus](bunched-lambda-calculus-alpha-lambda.md), [Subject reduction for the basic bunched lambda-calculus](subject-reduction-for-alpha-lambda.md) and [Strong normalization for the basic bunched lambda-calculus](strong-normalization-for-alpha-lambda.md). A good expansion gives a proof-term calculus and explicit reduction and commuting-conversion rules for all connectives of propositional NBI (including $\mathrm{I}, \ast, \top, \wedge, \vee$ and $\bot$), together with subject reduction and strong normalization, each on its own page from a current published source beyond Pym's 2002 monograph.

## Sources

- P. W. O'Hearn and D. J. Pym, "The Logic of Bunched Implications", *The Bulletin of Symbolic Logic* 5(2) (1999), 215-244, <https://doi.org/10.2307/421090>; author copy read from the first author's publication page, <http://www0.cs.ucl.ac.uk/staff/p.ohearn/papers/BI.pdf> (21 pp.): Section 2, Proposition 2 (p. 5).
- P. W. O'Hearn, "On bunched typing", *Journal of Functional Programming* 13(4) (2003), 747-796, <https://doi.org/10.1017/S0956796802004495>; author copy read from the author's publication page, <http://www.cs.ucl.ac.uk/staff/p.ohearn/papers/BunchedTyping.pdf> (45 pp.): Section 3.1 (pp. 8-9) and Section 4.1 (Propositions 4 and 5, pp. 15-16).
- M. Collinson, D. Pym and E. Robinson, "Bunched polymorphism", *Mathematical Structures in Computer Science* 18(6) (2008), 1091-1132, <https://doi.org/10.1017/S0960129508007159>; author copy read (42 pp.), <https://homepages.abdn.ac.uk/matthew.collinson/pages/research/writings/collinson-pym-Bunched-Polymorphism.pdf>: Section 2 (Figure 1, p. 7), Section 2.1 (p. 10) and Section 3 (Theorems 1 and 2, pp. 15-16).
- D. J. Pym, "Errata and Remarks for *The Semantics and Proof Theory of the Logic of Bunched Implications*", dated 1 January 2022, <https://www.cantab.net/users/david.pym/BI-monograph-errata.pdf>: abstract (p. 1).
