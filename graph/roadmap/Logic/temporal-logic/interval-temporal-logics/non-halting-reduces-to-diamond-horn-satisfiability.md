# Non-halting reduces to diamond Horn satisfiability over orders with an ascending chain unbounded above

Encode the [Turing machines with a left-end marker](turing-machines-with-a-left-end-marker.md) whose states and tape symbols are natural numbers, and the [Horn formulas of the Halpern–Shoham logic](horn-fragments-of-the-halpern-shoham-logic.md) over the propositional variables $p_0, p_1, p_2, \dots$, as natural numbers by structural encodings: they list the components of a machine (its states, tape symbols, distinguished states, blank and transition table) and the constructors of a formula, are primitive recursive and have primitive recursive decodings. There is a computable map $\mathcal A \mapsto \Psi_{\mathcal A}$ from these machines to these formulas such that, for every machine $\mathcal A$, the formula $\Psi_{\mathcal A}$ has no box operator ([it lies in the fragment](in-fragment-2.md) $\mathcal{HS}^\Diamond_{\mathit{horn}}$), and, for every [semantics](semantics.md), which chooses for each interval relation its strict or its weak endpoint tests:

1. if $\Psi_{\mathcal A}$ [holds](satisfies-at-2.md) at some interval under some [valuation](valuation.md) on the intervals of some linear order, then $\mathcal A$ diverges with empty input;
2. for every linear order $T$ that has an infinite ascending chain $x_0 < x_1 < x_2 < \cdots$ unbounded above in $T$, so that every element of $T$ lies below some $x_n$: if $\mathcal A$ diverges with empty input, there are a valuation on the intervals of $T$ and an interval of $T$ at which $\Psi_{\mathcal A}$ holds.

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
- [Removing boxes and conjunctions under modal operators from Horn formulas with fresh variables](removing-boxes-from-horn-formulas-with-fresh-variables.md), usable only once its two converse hypotheses are checked for every boxed label of the formulas; they fail for some semantics, so the extension to every semantics is still open

## Expansion

The source proves this in the proof of its Theorem 4.3 (i), first for the irreflexive semantics and then, with the formula $\Psi^r_{\mathcal A}$, for every semantics; the second construction is the one this page needs (pp. 22–28). A good expansion states, as separate pages with these locators:

1. The chessboard formula (50), built from the cover formulas of (49) for the horizontal and the vertical direction, with the relations $\prec^{\mathfrak M}_{\rightarrow}$ and $\prec^{\mathfrak M}_{\uparrow}$, the horizontal and vertical intervals and the squares that it defines in a model (pp. 25–26).
2. The successor-square formulas of (51)–(56), with their vertical versions, the formulas $\mathit{fill}[P]$, and the properties of these formulas in Claim 4.10 (pp. 26–27). The source writes out the cover formula for one direction and the successor formulas for one tick variable in one direction, and calls the remaining versions similar.
3. The formula $\varphi^r_{\mathit{enum}}$ of (57), which forces an infinite sequence of unit squares (Claim 4.11), and Claim 4.12 for orders with an infinite ascending chain unbounded above (pp. 27–28).
4. The grid formula $\varphi^r_{\mathit{grid}}$, obtained from the formulas (31)–(40) (pp. 23–24) as described on p. 28, and the placement of its variables on the squares forced by $\varphi^r_{\mathit{enum}} \wedge \varphi^r_{\mathit{grid}}$, the analogue for squares of Claim 4.8 (pp. 24, 28), which rests on [The up-neighbour properties determine the enumeration of the octant grid](up-neighbours-determine-the-octant-enumeration.md).
5. The formula $\Psi^r_{\mathcal A}$, with the clauses (41)–(46) (p. 25), whose transition clauses (45) use the [triples-to-cells function](triples-to-cells-function.md), and the formulas $\mathit{fill}[x]$ for the cell contents $x$ (p. 28); property 1 of this page from Claim 4.13 and [The triples-to-cells function determines the computation](triples-to-cells-function-determines-the-computation.md); property 2 from the model of Fig. 10 (p. 24), the construction in the proof of Claim 4.12 (p. 28) and the valuation (47) (p. 25), as the source indicates on p. 28.
6. The translation of the abbreviations of §2 (p. 7), which put boxes on the right of clauses and conjunctions under diamonds, into formulas without box operators. A [general translation with fresh variables](removing-boxes-from-horn-formulas-with-fresh-variables.md) has a page. For a box $[R]$ it needs that $\bar R$ is the converse of $R$, which [fails for some semantics](converses-of-the-interval-relations.md): when $R$ and $\bar R$ have different tests, and for $A$ and $\bar A$ unless both have the weak tests. Since this page is about every semantics, compare the boxes in the formulas of items 1 to 5 with these conditions. The computability of the map $\mathcal A \mapsto \Psi^r_{\mathcal A}$ remains, too.

## Sources

- D. Bresolin, A. Kurucz, E. Muñoz-Velasco, V. Ryzhikov, G. Sciavicco and M. Zakharyaschev, *Horn fragments of the Halpern–Shoham interval temporal logic*, ACM Transactions on Computational Logic 18(3), Article 22, 2017, doi:10.1145/3105909; read as arXiv:1604.03515v5, <https://arxiv.org/abs/1604.03515v5>, whose page numbers are used: §2, the semantics and the abbreviations (pp. 5–7); proof of Theorem 4.3 (i), the reduction of non-halting with the formula $\Psi^r_{\mathcal A}$ for every semantics, Claim 4.13 and the paragraph after it (pp. 22–28); item 2 is the case of chains unbounded above of the satisfiability claim made there with Claim 4.12 (p. 28).
