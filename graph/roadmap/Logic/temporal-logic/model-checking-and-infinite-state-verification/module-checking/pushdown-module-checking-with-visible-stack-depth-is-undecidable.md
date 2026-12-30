# Pushdown module checking with visible stack depth and imperfect information against CTL is undecidable

There is no algorithm that decides, given an [open pushdown system](module-checking.md) $\mathcal S$ with visible stack content depth and a CTL formula $\varphi$ in positive normal form, whether $\mathcal M_{\mathcal S} \models_r \varphi$, that is, whether every strategy tree of the module $\mathcal M_{\mathcal S}$ satisfies $\varphi$.

This holds already if $\varphi$ belongs to the fragment $\mathrm{CTL}(\mathbf{EF}, \mathbf{EX}, \mathbf{AG}, \mathbf{AX})$ and $\mathcal S$ has only environment configurations, two stack symbols, which the environment cannot distinguish, and the following uniformity property, called *stability*: any two pairs of a control state and a top stack symbol that have the same visible parts and admit a transition have matching internal, push and pop transitions, whose target states and pushed symbols again have the same visible parts.

## Remarks

The source's claims beyond the statement above. Undecidability of pushdown module checking with imperfect information against CTL in general is due to Aminof, Murano and Vardi (CONCUR 2007), and if the stack content itself is visible the problem is decidable and 2EXPTIME-complete (Bozzelli, Section 1) (not read; unverified).

## Depends on

- [Module checking](module-checking.md)
- [CTL formulas](../../computation-tree-logic/formula.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of avoiding letters in triangular tables](undecidability-of-avoiding-letters-in-triangular-tables.md)
- [An open pushdown system that reads rows of letters from its stack](pushdown-system-reading-rows-from-its-stack.md)
- [A CTL formula that forces a triangular table](ctl-formula-forcing-a-triangular-table.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Decidability by multi-stack machines is closed under complement](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md), as the reduction goes to the complement of avoiding the forbidden letters.

## Expansion

A good expansion first compares the statement with Theorem 3 of Bozzelli's paper, which is proved there by a reduction from the Post correspondence problem, and checks the proof of Lemma 4 there.

## Sources

- L. Bozzelli, *New results on pushdown module checking with imperfect information*, in GandALF 2011, Electronic Proceedings in Theoretical Computer Science 54 (2011), 162–177, <https://doi.org/10.4204/EPTCS.54.12>, Section 4.1, Theorem 3, in the numbering of arXiv:1106.1239v1 (not read; unverified).

The statement as given here, with two stack symbols that the environment cannot tell apart, and the reduction used here, from triangular tables, are derived here.
