# Global sabotage satisfiability is undecidable

No algorithm decides, given a formula of $\mathcal{ML}(\langle gsb\rangle)$, whether it is true
at some world of a nonempty, single-relation Kripke model. The language permits only
$\langle gsb\rangle$ as a relation-changing diamond in addition to the basic modal
connectives. The diamond performs deletion of an existing edge anywhere in the model and
then stays at the current world.

**Reduction.** The construction in §4 starts from
[monomodal memory logic satisfiability](monomodal-memory-satisfiability-undecidable.md).
It uses a fresh letter $s$ and checks for outgoing edges to $s$-worlds from unmarked worlds
up to the modal depth of the input. In the intended encoding, remember deletes the outgoing
marking edge without moving the evaluation world, and known is tested by $\neg\Diamond s$.
The construction takes a memory formula in proper normal form, which tests whether the
world is already known before applying remember (§3, Definition 6, p. 5).

## Depends on

- [Relation-changing modal logics](relation-changing-modal-logics.md)
- [Kripke model](../kripke-semantics/kripke-model.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Monomodal memory logic satisfiability is undecidable](monomodal-memory-satisfiability-undecidable.md)
- [Delete rel](delete-rel.md)
- [Update valuation](update-valuation.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

State and link the uniqueness of the marking successor and the correctness of the monomodal
reduction in both directions. For the remember step, check C. Areces, R. Fervari, G. Hoffmann
and M. Martel, “Satisfiability for relation-changing logics,” *Journal of Logic and Computation*
28(7):1443–1470, 2018, <https://doi.org/10.1093/logcom/exy022>, §4.2.1, “Global Sabotage,”
Definition 26, Proposition 28 and the proof of Lemma 29 (pp. 18–20 in the
[author-hosted 2018 copy](https://carlosareces.github.io/content/papers/files/jlc18.pdf),
not the version of record). That copy strengthens the structural condition so that a single
deletion removes the only marking successor at a relevant, as yet unremembered world.

## Sources

- C. Areces, R. Fervari, G. Hoffmann and M. Martel, “Undecidability of Relation-Changing Modal Logics,” *Dynamic Logic: New Trends and Applications* (DALI 2017), LNCS 10669, 2018, pp. 1–16, <https://doi.org/10.1007/978-3-319-73579-5_1> ([proceedings PDF](https://www.informatik.uni-bremen.de/tdki/research/papers/2017/dali17.pdf)): §2, Definitions 1–3, pp. 3–4; §4, Theorem 2, p. 6; §4, “Global Sabotage,” Definition 9, Propositions 2–3 and Lemma 2, pp. 8–9.
