# Global bridge satisfiability is undecidable

No algorithm decides, given a formula of $\mathcal{ML}(\langle gbr\rangle)$, whether it is true
at some world of a nonempty, single-relation Kripke model. The language permits only
$\langle gbr\rangle$ as a relation-changing diamond in addition to the basic modal
connectives. The diamond performs insertion of a missing edge anywhere in the model and
then stays at the current world.

## Depends on

- [Relation-changing modal logics](relation-changing-modal-logics.md)
- [Kripke model](../kripke-semantics/kripke-model.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Monomodal memory logic satisfiability is undecidable](monomodal-memory-satisfiability-undecidable.md)
- [Every memory-logic formula has an equivalent formula in proper normal form](memory-logic-proper-normal-form-equivalent.md)
- [Memory satisfiability reduces to global bridge satisfiability](global-bridge-satisfiability-undecidable-proof/memory-satisfiability-reduces-to-global-bridge-satisfiability.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Remarks

**Reduction.** The construction in §4 uses a fresh letter $s$. The initial structure rules out reachable
$s$-worlds up to one step more than the modal depth of the input. In the intended encoding,
remember adds an edge from the current world to an $s$-world, and known tests $\Diamond s$.
The global operator adds the edge without moving the evaluation world.
The construction starts from [monomodal memory logic satisfiability](monomodal-memory-satisfiability-undecidable.md)
in proper normal form, which tests whether a world is already known before applying
remember (§3, Definition 6, p. 5).

## Sources

- C. Areces, R. Fervari, G. Hoffmann and M. Martel, “Undecidability of Relation-Changing Modal Logics,” *Dynamic Logic: New Trends and Applications* (DALI 2017), LNCS 10669, 2018, pp. 1–16, <https://doi.org/10.1007/978-3-319-73579-5_1> ([proceedings PDF](https://www.informatik.uni-bremen.de/tdki/research/papers/2017/dali17.pdf)): §2, Definitions 1–3, pp. 3–4; §4, Theorem 2, p. 6; §4, “Global Bridge,” Definition 11 and Lemma 5, pp. 11–12.
