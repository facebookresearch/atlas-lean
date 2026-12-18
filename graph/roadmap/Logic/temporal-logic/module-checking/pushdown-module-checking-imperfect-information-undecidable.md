# Pushdown module checking with imperfect information against CTL is undecidable

Module checking open pushdown systems against CTL when the environment sees only part of the state is undecidable, even if the environment always sees the depth of the stack and the formula uses only EF, EX, AG and AX.

**Theorem (Bozzelli).** [Pushdown module checking](module-checking.md) with imperfect information against CTL is undecidable when restricted to open pushdown systems with visible stack content depth. That is, there is no algorithm that decides, given an OPD $\mathcal S$ with visible stack content depth and a CTL formula $\varphi$ in positive normal form, whether every strategy tree of the induced module $\mathcal M_{\mathcal S}$ (respecting the environment's imperfect information) satisfies $\varphi$. Undecidability holds even when $\varphi$ lies in the fragment $\mathrm{CTL}(\mathbf{EF}, \mathbf{EX}, \mathbf{AG}, \mathbf{AX})$ and $\mathcal S$ is *stable* and has only environment configurations. This is Theorem 3 of the source, proved by a reduction from the Post correspondence problem.

Stability is a uniformity condition on enabled internal, push and pop transitions at nonterminal pairs of control state and top stack symbol. If two such pairs have the same visible parts, a transition from either has a matching transition of the same kind from the other, with the same visible target control state and, in the push case, the same visible pushed symbol. Seeing the depth of the stack does not require seeing all its contents.

## Depends on

- [Module checking](module-checking.md)
- [CTL formulas](../computation-tree-logic/formula.md)
- [Pushdown automaton](../../../TheoryOfComputation/automata-and-formal-languages/context-free-grammars-and-parsing/pushdown-automata/pda.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

- [Non-solution of the Post correspondence problem reduces to pushdown module checking with visible stack depth](pcp-reduces-to-pushdown-module-checking.md)

## Proof depends on

- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Decidability by multi-stack machines is closed under complement](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md)

## Proof sketch

Section 4.1 of the source defines PCP with both words in every pair nonempty and explicitly states undecidability for that restriction, citing Hopcroft and Ullman. The [general PCP result](../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-pcp.md) allows empty words and alone does not imply the restricted result. The construction sends a nonempty-word instance to a module and a formula that is true on all its strategy trees exactly when the instance has no solution. A module-checking decider would therefore decide the complement of this restricted PCP, hence also its solution problem.

## Sources

- L. Bozzelli, "New results on pushdown module checking with imperfect information", in *Proceedings of the Second International Symposium on Games, Automata, Logics and Formal Verification (GandALF 2011)*, Electronic Proceedings in Theoretical Computer Science 54, 2011, pp. 162–177, <https://doi.org/10.4204/EPTCS.54.12>; numbers from arXiv:1106.1239v1, <https://arxiv.org/abs/1106.1239v1>: Section 4.1: the definition and undecidability of nonempty-word PCP and Theorems 3 and 4.
