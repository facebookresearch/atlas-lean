# Finite action models

Action models, introduced by Baltag, Moss and Solecki, generalize public announcements. An action model describes the possible events, their preconditions and the events each agent considers possible. Product update combines these event relations with the world relations of an epistemic model; the updated worlds are those world-event pairs at which the event's precondition is true, with the old world's valuation. The action modality $[A,e]F$ says that after the pointed action $(A,e)$, if executable, $F$ holds. A public announcement is the single-event case: the event has a loop for every agent and its precondition is the announced formula.

Without common knowledge, the reduction axioms allow elimination of action modalities up to provable equivalence with static multi-agent modal formulas. Over action-friendly base logics, the action calculus is sound, and reduction then transfers completeness from the base logic. The common-knowledge extension has separate syntax and semantics; its axiomatization is a separate problem from elimination in the language without common knowledge.

## Models and semantics

- [Action models](action-model.md)
- [Product update by an action model](product-update.md)
- [Formulas of epistemic action logic](formula.md)
- [Satisfaction in epistemic action logic](satisfaction.md)
- [Product update preserves reflexivity, transitivity and Euclideanness](product-update-closure.md)

## Reduction without common knowledge

- [Action-friendly modal logics](action-friendly-logic.md)
- [Reduction axioms for epistemic action logic](reduction-axioms.md)
- [Theorems of epistemic action logic](derivable.md)
- [Normality of a fixed action from Boolean reduction and necessitation](normality-of-a-fixed-action-from-boolean-reduction-and-necessitation.md)
- [Simultaneous congruence at disjoint action formula positions](simultaneous-congruence-at-disjoint-action-formula-positions.md)
- [Reduction theorem for epistemic action logic](reduction-theorem.md)
- [Soundness of epistemic action logic](soundness.md)
- [Soundness and completeness for action-friendly logics](soundness-and-completeness.md)

## Common knowledge

- [Action-model formulas with common knowledge](common-knowledge-formula.md)
- [Satisfaction of action-model formulas with common knowledge](common-knowledge-satisfaction.md)
- [Axiomatizing action-model logic with common knowledge](common-knowledge-calculus.md)
- [The action-model calculus with common knowledge](eal-c-calculus.md)
- [Soundness and completeness of action-model logic with common knowledge](soundness-and-completeness-with-common-knowledge.md)

## Sources

- A. Baltag and B. Renne, [*Dynamic Epistemic Logic*, Stanford Encyclopedia of Philosophy, first published 24 June 2016, Fall 2026 edition, §§3.1–3.3](https://plato.stanford.edu/archives/fall2026/entries/dynamic-epistemic/#ActiModeDescCompInfoScen); see especially [§3.2, Figure 4 and its discussion](https://plato.stanford.edu/archives/fall2026/entries/dynamic-epistemic/#Fig4) for the single-event public announcement.
- J. van Benthem, J. van Eijck and B. Kooi, “Logics of communication and change”, *Information and Computation* 204(11), 1620–1662 (2006), [version of record](https://pure.rug.nl/ws/portalfiles/portal/6701222/sdarticle.pdf), §4.1, Definitions 32–33, and §§4.2–4.4 for the richer base language of epistemic PDL.
