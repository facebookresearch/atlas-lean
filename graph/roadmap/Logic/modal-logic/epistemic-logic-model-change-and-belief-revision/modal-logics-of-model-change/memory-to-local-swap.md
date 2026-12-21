# Memory satisfiability reduces to local swap satisfiability

There is a computable translation from formulas of $\mathcal{ML}(\mathsf r,\mathsf k)$
to formulas of $\mathcal{ML}(\langle sw\rangle)$ that preserves and reflects satisfiability.
On the source side, satisfiability uses initially empty memory. The distinct markers $s,sw$
are chosen not to occur in the input formula. There is no normal form assumption on the input.

The translation uses two fresh letters, $s$ for the spy and $sw$ for switch worlds. An
unremembered world has an outgoing edge to its switch world. The remember simulation
traverses and reverses that edge and then follows the reversed edge back. The test for known
is $\neg\Diamond sw$; the already remembered branch needs no reversal.

## Depends on

- [Monomodal memory logic](monomodal-memory-logic.md)
- [Relation-changing modal logics](relation-changing-modal-logics.md)
- [Kripke model](../../kripke-semantics/kripke-model.md)

## Proof depends on

- [Reverse rel](reverse-rel.md)
- [Update valuation](update-valuation.md)
- [The switch frame for local swap](switch-frame-for-local-swap.md)

## Expansion

Remaining results: the correspondence between memories and switch-edge orientations on the constructed frame, with its single-edge update; uniqueness of switch successors and exclusion of shared switches in the simulated part of an arbitrary model of the two-letter constraints, and the satisfaction invariant for subformulas of the input.

## Sources

- R. A. Fervari, *Relation-Changing Modal Logics*, PhD thesis, Universidad Nacional de Córdoba, 2014, §5.3, Definition 5.3.1 and Theorems 5.3.2–5.3.3, pp. 61–63, for the two-letter translation.
- C. Areces, R. Fervari, G. Hoffmann and M. Martel, “Undecidability of Relation-Changing Modal Logics,” *Dynamic Logic: New Trends and Applications* (DALI 2017), LNCS 10669, 2018, pp. 1–16, <https://doi.org/10.1007/978-3-319-73579-5_1>, §4, “Local Swap,” proof of Lemma 6, forward direction, p. 13, for the switch relation only. The one-letter translation in that lemma assumes proper normal form.
