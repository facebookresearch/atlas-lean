# The valid formulas of arbitrary arrow update logic with common knowledge are neither r.e. nor co-r.e.

Let $A$ be a finite set of at least five agents and $P = \{p_0, p_1, \dots\}$ a countably infinite set of propositional variables, and encode the formulas of [arbitrary arrow update logic with common knowledge](../arrow-update-logic-and-arbitrary-arrow-update.md) AAULC over $P$ and $A$ as natural numbers by a primitive recursive encoding with primitive recursive decoding, with common knowledge $C$ along paths of length zero or more. The valid formulas of AAULC, those true at every world of every model, form a set that is neither [recognizable by a multi-stack machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md) nor [co-recognizable by a multi-stack machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md).

The page assumes the encoding of formulas and the reading of $C$.

## Remarks

The source's claims beyond the statement above. The source works with a countable set $\mathcal P$ of atoms and a finite set $\mathcal A$ of agents, of which its proof uses five, so that $|\mathcal A| \ge 5$ (Section 2, p. 374), and later uses that $\mathcal P$ is countably infinite (Section 4, p. 377); it fixes no encoding of formulas, and the page adds one. As its Corollary 2, the source concludes that AAULC has no finitary axiomatization (Section 4, p. 380). Its abstract states that encoding the runs of Turing machines in AAULC shows that neither validity nor satisfiability in AAULC is recursively enumerable, and hence that AAULC has no recursive axiomatization (p. 373). It also remarks that the proof could be adapted to a single agent at the cost of much heavier notation, an adaptation that it does not carry out (Section 2, p. 374).

The source states Corollary 1 right after Theorem 1 (Section 4, p. 380), which [Validity in arbitrary arrow update logic with common knowledge encodes halting and non-halting](validity-encodes-halting.md) states for the machines of [Turing machines with a start state and an end state](turing-machines-with-an-end-state.md) whose start state does not recur. The step from Theorem 1 to Corollary 1 rests on the halting problem for these machines, run from the blank tape as on [Halting of a Turing machine from the blank tape](halting-from-the-blank-tape.md). The source recalls as well known, citing its reference [12], A. M. Turing, *On computable numbers, with an application to the Entscheidungsproblem*, Proceedings of the London Mathematical Society s2-42(1):230–265, 1937, that the halting machines form a recursively enumerable set and the non-halting ones do not, and it assumes without loss of generality, without saying how the assumption is met, that the start state does not recur (Section 3, p. 376).

## Depends on

- [Arrow update logic and arbitrary arrow update logic](../arrow-update-logic-and-arbitrary-arrow-update.md)
- [Recognizability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Co-recognizability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md)

## Proof depends on

- [Validity in arbitrary arrow update logic with common knowledge encodes halting and non-halting](validity-encodes-halting.md)
- [Halting of a Turing machine from the blank tape](halting-from-the-blank-tape.md)
- [The halting problem is not co-recognizable by multi-stack machines](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-co-recognizable-halting.md)
- [Recognizability transfers along mapping reductions](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-recognizable-of-many-one-reducible.md)
- [Compiling partial recursive codes to blank-tape machines with a nonrecurring start state](blank-tape-halting-reduction.md)
- [Primitive recursive reductions of blank-tape halting and its complement to AAULC validity](computable-machine-formulas.md)

## Sources

- L. B. Kuijer, "Arbitrary arrow update logic with common knowledge is neither RE nor co-RE", in J. Lang (ed.), *Proceedings of the Sixteenth Conference on Theoretical Aspects of Rationality and Knowledge (TARK 2017)*, Electronic Proceedings in Theoretical Computer Science 251, 2017, pp. 373–381, <https://doi.org/10.4204/EPTCS.251.27>; read in the published version as distributed on arXiv (arXiv:1707.08754v1, <https://arxiv.org/abs/1707.08754v1>), whose page numbers are used: abstract, p. 373; Section 2, p. 374; Section 3, p. 376; Section 4, Theorem 1, Corollaries 1 and 2, p. 380.
