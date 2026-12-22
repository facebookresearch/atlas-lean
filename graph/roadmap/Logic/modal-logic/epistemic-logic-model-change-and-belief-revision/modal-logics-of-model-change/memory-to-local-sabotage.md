# Memory satisfiability reduces to local sabotage satisfiability

There is a computable translation from formulas of $\mathcal{ML}(\mathsf r,\mathsf k)$
to formulas of $\mathcal{ML}(\langle sb\rangle)$ that preserves and reflects satisfiability.
On the source side, satisfiability uses initially empty memory. The marker $s$ is chosen not
to occur in the input formula. There is no normal form assumption on the input.

The translation uses a fresh letter $s$ for a spy point. The structural constraints connect the
spy to the worlds of the simulated model in both directions. At an unremembered world, the
translation of remember uses two local sabotage moves: delete the edge from the current world
to the spy, then delete the edge back. The test for known is $\neg\Diamond s$. The branch for
an already remembered world evaluates the continuation without another deletion.

## Depends on

- [Monomodal memory logic](monomodal-memory-logic.md)
- [Relation-changing modal logics](relation-changing-modal-logics.md)
- [Kripke model](../../kripke-semantics/kripke-model.md)

## Proof depends on

- [Delete rel](delete-rel.md)
- [Update valuation](update-valuation.md)

## Expansion

Separate the structural constraints’ generated-component and return-edge properties (Proposition 5.1.2) from the induction proving equisatisfiability (Theorem 5.1.4).

## Sources

- R. A. Fervari, *Relation-Changing Modal Logics*, accepted PhD thesis, Universidad Nacional de Córdoba, 2014 ([thesis PDF](https://meals-project.eu/sites/default/files/thesis_0.pdf)): §5.1, Definitions 5.1.1 and 5.1.3, Proposition 5.1.2 and Theorems 5.1.4–5.1.5, pp. 54–57.
