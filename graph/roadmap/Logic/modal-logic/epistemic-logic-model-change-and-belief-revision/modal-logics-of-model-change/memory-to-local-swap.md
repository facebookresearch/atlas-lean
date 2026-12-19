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

## Expansion

The thesis gives the proof of Theorem 5.3.2 only in outline (p. 63). State the structural
facts that give each simulated world a unique switch successor and prevent two worlds from
sharing a switch. For the induction invariant relating the memory to the reversed edges,
adapt the argument in DALI §4, “Local Swap,” Definition 12, Proposition 5 and the proof of
Lemma 6 (pp. 12–13). That argument uses a one-letter translation and inputs in proper normal
form, unlike the thesis's two-letter translation.

## Sources

- R. A. Fervari, *Relation-Changing Modal Logics*, accepted PhD thesis, Universidad Nacional de Córdoba, 2014 ([thesis PDF](https://meals-project.eu/sites/default/files/thesis_0.pdf)): §5.3, Definition 5.3.1 and Theorems 5.3.2–5.3.3, pp. 61–63.
- C. Areces, R. Fervari, G. Hoffmann and M. Martel, “Undecidability of Relation-Changing Modal Logics,” *Dynamic Logic: New Trends and Applications* (DALI 2017), LNCS 10669, 2018, pp. 1–16, <https://doi.org/10.1007/978-3-319-73579-5_1> ([published chapter](https://www.informatik.uni-bremen.de/tdki/research/papers/2017/dali17.pdf)): §4, “Local Swap,” Definition 12, Proposition 5 and proof of Lemma 6, pp. 12–13 (one-letter translation).
