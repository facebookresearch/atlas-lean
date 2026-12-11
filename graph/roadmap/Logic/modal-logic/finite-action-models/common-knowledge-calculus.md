# Axiomatizing action-model logic with common knowledge

In the language EAL+C, both event preconditions and formulas evaluated after actions may contain common knowledge. A proof system for this language must also account for the interaction of action modalities with common knowledge; the four reduction axiom schemes of EAL concern only the constructors used without common knowledge.

## Depends on

- [Action-model formulas with common knowledge](common-knowledge-formula.md)
- [Satisfaction of action-model formulas with common knowledge](common-knowledge-satisfaction.md)
- [Reduction axioms for epistemic action logic](reduction-axioms.md)

## Expansion

State a source-verified calculus for a specified class of models and its soundness and completeness theorem, with separate pages for the action/common-knowledge rule and its soundness and the completeness proof's prerequisites. Keep the exact scope of the source's proof system: the calculus for ordinary common knowledge in action-model logic is distinct from a reduction into epistemic PDL. For the latter route, state the update language and the program transformation separately before linking the reduction theorem.

## Sources

- A. Baltag and B. Renne, [*Dynamic Epistemic Logic*, Fall 2026 edition, Appendix G §3, “Adding common knowledge”](https://plato.stanford.edu/archives/fall2026/entries/dynamic-epistemic/appendix-G-EAL.html#CK): the EAL+C language and the action/common-knowledge approach.
- J. van Benthem, J. van Eijck and B. Kooi, “Logics of communication and change”, *Information and Computation* 204(11), 1620–1662 (2006), [version of record](https://pure.rug.nl/ws/portalfiles/portal/6701222/sdarticle.pdf), §4.2, Definition 35 and the reading of $[B^*]$, pp. 1644–1646; §4.3, Definitions 38–39, p. 1646; §4.4, Theorem 45, p. 1649, Theorem 48, pp. 1652–1653, and Theorem 49, p. 1653: the separate extension LCC, which reduces updates into epistemic PDL, a static language that already expresses common knowledge.
