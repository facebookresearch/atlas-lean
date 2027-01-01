# Halting reduces to diamond Horn satisfiability over finite orders

Encode the [Turing machines with a left-end marker](turing-machines-with-a-left-end-marker.md) whose states and tape symbols are natural numbers, and the [Horn formulas of the Halpern–Shoham logic](horn-fragments-of-the-halpern-shoham-logic.md) over the propositional variables $p_0, p_1, p_2, \dots$, as natural numbers by structural encodings: they list the components of a machine (its states, tape symbols, distinguished states, blank and transition table) and the constructors of a formula, are primitive recursive and have primitive recursive decodings. There is a computable map $\mathcal A \mapsto \Psi^{\mathit{fin}}_{\mathcal A}$ from these machines to these formulas such that, for every machine $\mathcal A$, the formula $\Psi^{\mathit{fin}}_{\mathcal A}$ has no box operator ([it lies in the fragment](in-fragment-2.md) $\mathcal{HS}^\Diamond_{\mathit{horn}}$), and, for every [semantics](semantics.md), which chooses for each interval relation its strict or its weak endpoint tests, the following are equivalent:

1. $\Psi^{\mathit{fin}}_{\mathcal A}$ [holds](satisfies-at-2.md) at some interval under some [valuation](valuation.md) on the intervals of some finite linear order;
2. $\mathcal A$ halts with empty input.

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

## Expansion

The source proves this in the proof of its Theorem 4.3 (ii) by modifying the formula $\Psi^r_{\mathcal A}$ of its proof of part (i), which the Expansion of [Non-halting reduces to diamond Horn satisfiability over orders with an ascending chain unbounded above](non-halting-reduces-to-diamond-horn-satisfiability.md) breaks down (p. 28). The modification uses a fresh variable $\mathit{end}$ and the clauses (58) and (59). A good expansion states, as separate pages:

1. the modified formula $\Psi^{\mathit{fin}}_{\mathcal A}$ and its translation into a formula without box operators, and the computability of $\mathcal A \mapsto \Psi^{\mathit{fin}}_{\mathcal A}$;
2. that in a model on a finite linear order satisfying it, the unit squares form a finite sequence that carries the computation of $\mathcal A$ up to a configuration with the halt state, by the finite versions of Claims 4.10, 4.11 and 4.13 and of the square version of Claim 4.8; this needs Claim 4.6 for initial segments $n \lt B$ of the enumeration, which the source states with the properties (a.1)–(a.5) (pp. 22–23) and which [The up-neighbour properties determine the enumeration of the octant grid](up-neighbours-determine-the-octant-enumeration.md) states only for the whole enumeration, so a page for initial segments is still needed;
3. that a halting computation gives a model on some finite linear order, a direction for which the source gives no construction beyond the modified clauses.

## Sources

- D. Bresolin, A. Kurucz, E. Muñoz-Velasco, V. Ryzhikov, G. Sciavicco and M. Zakharyaschev, *Horn fragments of the Halpern–Shoham interval temporal logic*, ACM Transactions on Computational Logic 18(3), Article 22, 2017, doi:10.1145/3105909; read as arXiv:1604.03515v5, <https://arxiv.org/abs/1604.03515v5>, whose page numbers are used: proof of Theorem 4.3 (ii), the reduction of halting to satisfiability over finite orders with the clauses (58) and (59) and the modified generating clauses (p. 28), building on the proof of part (i) (pp. 22–28).
