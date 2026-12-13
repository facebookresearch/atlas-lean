# The valid formulas of arbitrary arrow update logic with common knowledge are neither r.e. nor co-r.e.

Let $A$ be a finite set of at least five agents and $P = \{p_0, p_1, \dots\}$ a countably infinite set of propositional variables, and encode the formulas of [arbitrary arrow update logic with common knowledge](../arrow-update-logic-and-arbitrary-arrow-update.md) AAULC over $P$ and $A$ as natural numbers by a primitive recursive encoding with primitive recursive decoding, with common knowledge $C$ along paths of length zero or more. The set of valid formulas of AAULC, those true at every world of every model, is neither [recognizable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md) nor [co-recognizable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md).

The page assumes the encoding of formulas and the reading of $C$.

## Remarks

The source states: "**Corollary 1.** The set of valid formulas of AAULC is neither RE not co-RE." (Section 4, p. 380), after its Theorem 1, and cites for machines: "It is well known that the halting Turing machines are recursively enumerable, but the non-halting ones are not [12]." (Section 3, p. 376), where [12] is A. M. Turing, "On computable numbers, with an application to the Entscheidungsproblem", *Proceedings of the London Mathematical Society* s2-42(1):230–265, 1937. It fixes the setting with "Let $\mathcal P$ be a countable set of propositional atoms, and let $\mathcal A$ be a finite set of agents. We use five agents in our proof, so we assume that $|\mathcal A| \ge 5$." (Section 2, p. 374) and "since $\mathcal P$ is countably infinite" (Section 4, p. 377); it fixes no encoding of formulas, and the page adds one.

The source's claims beyond the statement above. "**Corollary 2.** AAULC does not have a finitary axiomatization." (Section 4, p. 380). "By encoding the execution of a Turing machine in AAULC, we show that neither the valid formulas nor the satisfiable formulas of AAULC are recursively enumerable. In particular, it follows that AAULC does not have a recursive axiomatization." (abstract, p. 373). "The proof can be modified to use only one agent, but such modification requires a lot of complicated notation so we do not so here." (Section 2, p. 374); the source gives no proof of this.

## Depends on

- [Arrow update logic and arbitrary arrow update logic](../arrow-update-logic-and-arbitrary-arrow-update.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Co-recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md)

## Proof depends on

- [Validity in arbitrary arrow update logic with common knowledge encodes halting and non-halting](validity-encodes-halting.md)
- [Halting of a Turing machine from the blank tape](halting-from-the-blank-tape.md)
- [The halting problem is not co-recognizable by multi-stack machines](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/not-tm2-co-recognizable-halting.md)
- [Recognizability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-recognizable-of-many-one-reducible.md)

## Sources

- L. B. Kuijer, "Arbitrary arrow update logic with common knowledge is neither RE nor co-RE", in J. Lang (ed.), *Proceedings of the Sixteenth Conference on Theoretical Aspects of Rationality and Knowledge (TARK 2017)*, Electronic Proceedings in Theoretical Computer Science 251, 2017, pp. 373–381, <https://doi.org/10.4204/EPTCS.251.27>; read in the published version as distributed on arXiv (arXiv:1707.08754v1, <https://arxiv.org/abs/1707.08754v1>), whose page numbers are used: abstract, p. 373; Section 2, p. 374; Section 3, p. 376; Section 4, Theorem 1, Corollaries 1 and 2, p. 380.
