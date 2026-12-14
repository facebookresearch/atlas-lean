# Non-solution of the Post correspondence problem reduces to pushdown module checking with visible stack depth

For every instance of the Post correspondence problem with nonempty tile words one can effectively build a stable open pushdown system with visible stack depth and a CTL formula that holds in its module exactly when the instance has no solution.

An instance of the Post correspondence problem is a tuple $\mathcal I = ((u^1_1, \ldots, u^1_n), (u^2_1, \ldots, u^2_n))$ with $n \ge 1$ and nonempty finite words $u^1_i, u^2_i$ over an alphabet $A$; a solution is a nonempty sequence $i_1, \ldots, i_k$ in $\{1, \ldots, n\}$ with $u^1_{i_1} \cdots u^1_{i_k} = u^2_{i_1} \cdots u^2_{i_k}$.

**Lemma (Bozzelli).** For every such instance $\mathcal I$ one can effectively build an open pushdown system $\mathcal S$ with visible stack content depth, stable and having only environment configurations, and a formula $\varphi$ of $\mathrm{CTL}(\mathbf{EF}, \mathbf{EX}, \mathbf{AG}, \mathbf{AX})$, such that $\mathcal I$ has no solution if and only if every strategy tree of the induced module $\mathcal M_{\mathcal S}$ satisfies $\varphi$ ([pushdown module checking](module-checking.md) with imperfect information).

Here stability is a uniformity condition: any two non-terminal pairs (control state, top stack symbol) with the same visible parts have matching internal, push and pop transitions whose targets, and pushed symbols, again have the same visible parts.

## Depends on

- [Module checking](module-checking.md)
- [CTL formulas](../computation-tree-logic/formula.md)
- [Pushdown automaton](../../../TheoryOfComputation/context-free-languages/grammars-and-pushdown-automata/pushdown-automata/pda.md)

## Proof depends on

See Expansion for the marked-tree lemmas.

## Expansion

The reduction first encodes a candidate index sequence and the reversal of its proposed common word. Different placements of a hidden mark pick an index to check, while retaining identical visible histories. For a completed word the two witness trees check the top and bottom factorizations. Uniform pruning keeps these witnesses consistent on observationally indistinguishable histories. Propositions 1 and 2 give a formula $\psi_{\mathcal I}$ for the solution property on marked trees with witnesses. Lemma 4 builds the stable open pushdown system and a formula $\phi$ selecting those trees among its strategy trees. Thus a solution exists exactly when some strategy tree satisfies $\phi\land\psi_{\mathcal I}$. Taking the negation of that formula, pushed down with $\mathbf{EF}/\mathbf{AG}$ and $\mathbf{EX}/\mathbf{AX}$ duality, gives $\varphi$. It holds on every strategy tree exactly when the instance has no solution.

A good expansion gives pages for the marked trees and witness conditions (Propositions 1 and 2) and for the pushdown construction realizing them via observation-uniform pruning (Lemma 4).

## Sources

- L. Bozzelli, "New results on pushdown module checking with imperfect information", in *Proceedings of the Second International Symposium on Games, Automata, Logics and Formal Verification (GandALF 2011)*, Electronic Proceedings in Theoretical Computer Science 54, 2011, pp. 162–177, <https://doi.org/10.4204/EPTCS.54.12>; numbers from arXiv:1106.1239v1, <https://arxiv.org/abs/1106.1239v1>: Section 4.1: the Post correspondence problem as defined there, Theorem 4, Propositions 1 and 2 and Lemma 4; §2 for stability and reactive satisfaction.
