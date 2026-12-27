# Global swap satisfiability is undecidable

No algorithm decides, given a formula of $\mathcal{ML}(\langle gsw\rangle)$, whether it is true
at some world of a nonempty, single-relation Kripke model. The language permits only
$\langle gsw\rangle$ as a relation-changing diamond in addition to the basic modal
connectives. The diamond performs reversal of an existing edge anywhere in the model and
then stays at the current world.

**Reduction.** The construction in §4 uses a fresh letter $s$ to label worlds that can serve as memory
markers. In the intended encoding, remember reverses an incoming edge from such a world into
an outgoing edge, and known tests $\Diamond s$. The global operator reverses the edge without
moving the evaluation world.
The construction starts from monomodal memory logic satisfiability
in proper normal form, which tests whether a world is already known before applying
remember (§3, Definition 6, p. 5).

## Depends on

- [Relation-changing modal logics](relation-changing-modal-logics.md)
- [Kripke model](../../kripke-semantics/kripke-model.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Monomodal memory logic](monomodal-memory-logic.md)
- [Monomodal memory logic satisfiability is undecidable](monomodal-memory-satisfiability-undecidable.md)
- [Proper normal form of a memory-logic formula](memory-logic-proper-normal-form.md)
- [Every memory-logic formula has an equivalent formula in proper normal form](memory-logic-proper-normal-form-equivalent.md)
- [Modal depth of a memory-logic formula](memory-logic-modal-depth.md)
- [Reverse rel](reverse-rel.md)
- [Update valuation](update-valuation.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

For a memory formula of modal depth $d$, DALI Definition 13 (p. 14) and the journal's
Definition 39 (§4.2.3, p. 24) impose the same initial condition: no $s$-world is reachable
from the evaluation world in at most $d+1$ steps. DALI Proposition 6 and the journal's
Proposition 40 infer an incoming edge from a distinct $s$-world under the joint hypothesis
$\neg\Diamond s\wedge\langle gsw\rangle\Diamond s$. DALI Lemma 7 (p. 14) states the
satisfiability equivalence without proof. The journal's Lemma 41 (§4.2.3, p. 24) refers
to its global bridge result (Lemma 35, p. 22) and Proposition 40.

Link published proofs of the following results:

1. A structural condition under which every world initially reachable in at most $d$ steps
   from the evaluation world has an incoming edge from an $s$-world until it is first remembered.
2. The reduction is computable, including conversion to proper normal form. For every
   monomodal memory formula in that form not containing $s$, satisfiability with initially
   empty memory is equivalent to satisfiability of its global swap translation with this
   structural condition.

The 2015 thesis cited by the GandALF survey is a source to check for this step.

## Sources

- C. Areces, R. Fervari, G. Hoffmann and M. Martel, “Undecidability of Relation-Changing Modal Logics,” *Dynamic Logic: New Trends and Applications* (DALI 2017), LNCS 10669, 2018, pp. 1–16, <https://doi.org/10.1007/978-3-319-73579-5_1> ([proceedings PDF](https://www.informatik.uni-bremen.de/tdki/research/papers/2017/dali17.pdf)): §2, Definitions 1–3, pp. 3–4; §4, Theorem 2, p. 6; §4, “Global Swap,” Definition 13, Proposition 6 and Lemma 7, pp. 13–14.
- C. Areces, R. Fervari, G. Hoffmann and M. Martel, “Satisfiability for relation-changing logics,” *Journal of Logic and Computation* 28(7):1443–1470, 2018, doi:10.1093/logcom/exy022, read in the author-hosted 2018 copy, not the version of record: §4.1, Definitions 15–18, p. 13; §4.2.2, Lemma 35, p. 22; §4.2.3, “Global Swap,” Definition 39, Proposition 40 and Lemma 41, p. 24.
