# Non-halting reduces to diamond Horn satisfiability over orders with a descending chain unbounded below

Encode the [Turing machines with a left-end marker](turing-machines-with-a-left-end-marker.md) whose states and tape symbols are natural numbers, and the [Horn formulas of the Halpern–Shoham logic](horn-fragments-of-the-halpern-shoham-logic.md) over the propositional variables $p_0, p_1, p_2, \dots$, as natural numbers by structural encodings: they list the components of a machine (its states, tape symbols, distinguished states, blank and transition table) and the constructors of a formula, are primitive recursive and have primitive recursive decodings. There is a computable map $\mathcal A \mapsto \Psi^{\downarrow}_{\mathcal A}$ from these machines to these formulas such that, for every machine $\mathcal A$, the formula $\Psi^{\downarrow}_{\mathcal A}$ has no box operator ([it lies in the fragment](in-fragment-2.md) $\mathcal{HS}^\Diamond_{\mathit{horn}}$), and, for every [semantics](semantics.md), which chooses for each interval relation its strict or its weak endpoint tests:

1. if $\Psi^{\downarrow}_{\mathcal A}$ [holds](satisfies-at-2.md) at some interval under some [valuation](valuation.md) on the intervals of some linear order, then $\mathcal A$ diverges with empty input;
2. for every linear order $T$ that has an infinite descending chain $x_0 > x_1 > x_2 > \cdots$ unbounded below in $T$, so that every element of $T$ lies above some $x_n$: if $\mathcal A$ diverges with empty input, there are a valuation on the intervals of $T$ and an interval of $T$ at which $\Psi^{\downarrow}_{\mathcal A}$ holds.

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

- [Non-halting reduces to diamond Horn satisfiability over orders with an ascending chain unbounded above](non-halting-reduces-to-diamond-horn-satisfiability.md)

## Expansion

The source's proof of its Theorem 4.3 (i) treats only an order with an infinite ascending chain, and the source states that the case of an infinite descending chain needs symmetric versions of the formulas used, which it leaves to the reader (p. 22). A good expansion adds a page for the order-reversal correspondence between the interval relations of §2 (p. 6) and the mirrored formulas, and obtains this page with it from [Non-halting reduces to diamond Horn satisfiability over orders with an ascending chain unbounded above](non-halting-reduces-to-diamond-horn-satisfiability.md).

## Sources

- D. Bresolin, A. Kurucz, E. Muñoz-Velasco, V. Ryzhikov, G. Sciavicco and M. Zakharyaschev, *Horn fragments of the Halpern–Shoham interval temporal logic*, ACM Transactions on Computational Logic 18(3), Article 22, 2017, doi:10.1145/3105909; read as arXiv:1604.03515v5, <https://arxiv.org/abs/1604.03515v5>, whose page numbers are used. The source supplies the base construction, the formula $\Psi^r_{\mathcal A}$ with Claim 4.12 for ascending chains (pp. 22–28) and the remark on orders with an infinite descending chain (p. 22); the order-reversal modification is derived here. Also used: §2, the interval relations and the two semantics (p. 6).
