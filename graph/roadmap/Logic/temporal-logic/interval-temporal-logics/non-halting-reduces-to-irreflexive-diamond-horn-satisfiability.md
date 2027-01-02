# Non-halting reduces to diamond Horn satisfiability under the irreflexive semantics over orders with an infinite ascending chain

Encode the [Turing machines with a left-end marker](turing-machines-with-a-left-end-marker.md) whose states and tape symbols are natural numbers, and the [Horn formulas of the Halpern–Shoham logic](horn-fragments-of-the-halpern-shoham-logic.md) over the propositional variables $p_0, p_1, p_2, \dots$, as natural numbers by structural encodings: they list the components of a machine (its states, tape symbols, distinguished states, blank and transition table) and the constructors of a formula, are primitive recursive and have primitive recursive decodings. There is a computable map $\mathcal A \mapsto \Psi_{\mathcal A}$ from these machines to these formulas such that, for every machine $\mathcal A$, the formula $\Psi_{\mathcal A}$ has no box operator ([it lies in the fragment](in-fragment-2.md) $\mathcal{HS}^\Diamond_{\mathit{horn}}$), and, under the irreflexive [semantics](semantics.md), which chooses the strict endpoint tests for all twelve interval relations:

1. if $\Psi_{\mathcal A}$ [holds](satisfies-at-2.md) at some interval under some [valuation](valuation.md) on the intervals of some linear order, then $\mathcal A$ diverges with empty input;
2. for every linear order $T$ that has an infinite ascending chain $x_0 < x_1 < x_2 < \cdots$: if $\mathcal A$ diverges with empty input, there are a valuation on the intervals of $T$ and an interval of $T$ at which $\Psi_{\mathcal A}$ holds.

The intervals of a linear order are the pairs $\langle x, y\rangle$ with $x \le y$, punctual intervals included. The source fixes no encoding; the page assumes encodings of this kind.

## Depends on

- [Turing machines with a left-end marker and their computation from the empty tape](turing-machines-with-a-left-end-marker.md)
- [Horn fragments of the Halpern–Shoham logic](horn-fragments-of-the-halpern-shoham-logic.md)
- [Fragment](fragment.md)
- [In Fragment](in-fragment-2.md)
- [Semantics](semantics.md)
- [Valuation](valuation.md)
- [Satisfies At](satisfies-at-2.md)

## Proof depends on

- [The triples-to-cells function of a Turing machine](triples-to-cells-function.md)
- [The triples-to-cells function determines the computation](triples-to-cells-function-determines-the-computation.md)
- [The up-neighbour properties determine the enumeration of the octant grid](up-neighbours-determine-the-octant-enumeration.md)

## Expansion

The source proves this in the proof of its Theorem 4.3 (i), for the irreflexive semantics, before it turns to arbitrary semantics (pp. 22–25). A good expansion states, as separate pages with these locators:

1. The formula $\varphi_{\mathit{enum}}$, the conjunction of (14) (p. 16), (27) and (28), and Claim 4.5, which gives a unique infinite sequence of unit intervals (p. 22).
2. The formulas $\mathit{grid\_succ}_{\rightarrow}[\lambda_1, \lambda_2]$ and $\mathit{grid\_succ}_{\uparrow}[\lambda_1, \lambda_2]$ of (29) and (30), and Claim 4.7 (p. 23).
3. The grid formula $\varphi_{\mathit{grid}}$, the conjunction of (31)–(40), and Claim 4.8 on the placement of its variables (pp. 23–24), which rests on [The up-neighbour properties determine the enumeration of the octant grid](up-neighbours-determine-the-octant-enumeration.md).
4. The formula $\Psi_{\mathcal A}$, in which the clauses (41)–(46) (p. 25) are added to $\varphi_{\mathit{enum}}$ and $\varphi_{\mathit{grid}}$, whose transition clauses (45) use the [triples-to-cells function](triples-to-cells-function.md); property 1 of this page from Claim 4.9 and [The triples-to-cells function determines the computation](triples-to-cells-function-determines-the-computation.md); property 2 from the model of Fig. 10 (p. 24) and the valuation (47) (p. 25).
5. The translation of the abbreviations of §2 (p. 7), which put boxes on the right of clauses and conjunctions under diamonds, into formulas without box operators, with fresh variables; and the computability of the map $\mathcal A \mapsto \Psi_{\mathcal A}$.

## Sources

- D. Bresolin, A. Kurucz, E. Muñoz-Velasco, V. Ryzhikov, G. Sciavicco and M. Zakharyaschev, *Horn fragments of the Halpern–Shoham interval temporal logic*, ACM Transactions on Computational Logic 18(3), Article 22, 2017, doi:10.1145/3105909 (not read; unverified); read in arXiv:1604.03515v5, <https://arxiv.org/abs/1604.03515v5>, whose page numbers are used: §2, the semantics and the abbreviations (pp. 5–7); proof of Theorem 4.3 (i), the reduction of non-halting for the irreflexive semantics with the formula $\Psi_{\mathcal A}$, Claim 4.9 and the paragraph after it (pp. 22–25).
