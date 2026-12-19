# Memory satisfiability reduces to local bridge satisfiability

There is a computable translation from formulas of $\mathcal{ML}(\mathsf r,\mathsf k)$
to formulas of $\mathcal{ML}(\langle br\rangle)$ that preserves and reflects satisfiability.
On the source side, satisfiability uses initially empty memory. The distinct markers $s,b$
are chosen not to occur in the input formula. There is no normal form assumption on the input.

The translation uses two fresh letters, $s$ for spy worlds and $b$ for bridge worlds. The outer
formula enters the simulated model via a bridge world. To remember a world not yet in memory,
the local bridge steps add an edge to a spy world and an edge back. The test for known is
$\Diamond s$; the translation leaves an already remembered world unchanged.

## Depends on

- [Monomodal memory logic](monomodal-memory-logic.md)
- [Relation-changing modal logics](relation-changing-modal-logics.md)
- [Kripke model](../../kripke-semantics/kripke-model.md)

## Proof depends on

- [Add rel](add-rel.md)
- [Update valuation](update-valuation.md)

## Expansion

State the structural result for the two marked sets in Proposition 5.2.2 and the return-to-the-same-world argument needed for the remember case of Theorem 5.2.4.

## Sources

- R. A. Fervari, *Relation-Changing Modal Logics*, accepted PhD thesis, Universidad Nacional de Córdoba, 2014 ([thesis PDF](https://meals-project.eu/sites/default/files/thesis_0.pdf)): §5.2, Definitions 5.2.1 and 5.2.3, Proposition 5.2.2 and Theorems 5.2.4–5.2.5, pp. 58–61.
