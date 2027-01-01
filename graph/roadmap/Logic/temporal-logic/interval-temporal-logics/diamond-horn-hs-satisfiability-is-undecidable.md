# Satisfiability of diamond Horn interval logic is undecidable

Encode the [Horn formulas of the Halpern–Shoham logic](horn-fragments-of-the-halpern-shoham-logic.md) over the propositional variables $p_0, p_1, p_2, \dots$ as natural numbers by a structural encoding, one that encodes the constructors of a formula, is primitive recursive and has primitive recursive decoding, and let $\mathcal{HS}^\Diamond_{\mathit{horn}}$ be the fragment of the formulas without box operators ([membership of a formula in a fragment](in-fragment-2.md)). Fix a [semantics](semantics.md): for each of the twelve interval relations, either its strict endpoint tests (irreflexive) or its weak ones (reflexive). For a class $\mathcal C$ of linear orders, call a formula $\mathcal C$-satisfiable when it is [satisfiable](satisfiable.md) in $\mathcal C$ under this semantics: it holds at some interval under some valuation on the intervals of some member of $\mathcal C$. The intervals of a linear order are the pairs $\langle x, y\rangle$ with $x \le y$, punctual intervals included.

1. If $\mathcal C$ contains an infinite linear order, then no multi-stack machine [decides](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), for Horn formulas $\varphi$, whether $\varphi$ lies in $\mathcal{HS}^\Diamond_{\mathit{horn}}$ and is $\mathcal C$-satisfiable.
2. For the class $\mathrm{Fin}$ of finite linear orders, no multi-stack machine decides, for Horn formulas $\varphi$, whether $\varphi$ lies in $\mathcal{HS}^\Diamond_{\mathit{horn}}$ and is $\mathrm{Fin}$-satisfiable.

Both hold for every semantics, in particular for the reflexive and for the irreflexive semantics, which make the same choice for all twelve relations. The source fixes no encoding; the page assumes one of this kind.

## Remarks

The source's claims beyond the statement above. For box-only Horn formulas, the fragment $\mathcal{HS}^\Box_{\mathit{horn}}$ without diamond operators, satisfiability is P-complete over each nonempty class of dense linear orders under either semantics and over each nonempty class of discrete linear orders under the reflexive one (Theorem 3.5, p. 11); under the irreflexive semantics it is undecidable over each class of discrete linear orders with an infinite member, and over finite linear orders (Theorem 4.5, p. 32). For core formulas, whose clauses have a single premise or have two premises and conclusion $\bot$, satisfiability under the irreflexive semantics is undecidable over each class of linear orders with an infinite member, and over finite linear orders (Theorem 4.4, p. 28).

## Depends on

- [Horn fragments of the Halpern–Shoham logic](horn-fragments-of-the-halpern-shoham-logic.md)
- [Fragment](fragment.md)
- [In Fragment](in-fragment-2.md)
- [Semantics](semantics.md)
- [Satisfiable](satisfiable.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Non-halting reduces to diamond Horn satisfiability over orders with an ascending chain unbounded above](non-halting-reduces-to-diamond-horn-satisfiability.md)
- [Non-halting reduces to diamond Horn satisfiability over orders with a descending chain unbounded below](non-halting-reduces-to-satisfiability-over-descending-chains.md)
- [Non-halting reduces to diamond Horn satisfiability under the irreflexive semantics over orders with an infinite ascending chain](non-halting-reduces-to-irreflexive-diamond-horn-satisfiability.md)
- [Halting reduces to diamond Horn satisfiability over finite orders](halting-reduces-to-finite-diamond-horn-satisfiability.md)
- [Halting of Turing machines with a left-end marker from the empty tape is undecidable](halting-from-the-empty-tape-is-undecidable.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Decidability by multi-stack machines is closed under complement](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md)

## Expansion

The pages under Proof depends on give part 2; part 1 for every class $\mathcal C$ that contains an infinite linear order with an infinite ascending chain unbounded above or with an infinite descending chain unbounded below; and, under the irreflexive semantics, part 1 for every class $\mathcal C$ that contains an infinite linear order with an infinite ascending chain. Two cases are missing:

1. for semantics other than the irreflexive one, the classes $\mathcal C$ whose infinite members all have every infinite ascending chain bounded above and every infinite descending chain bounded below, such as the class containing only $\omega + 1$; the source's construction for arbitrary semantics (pp. 25–28) does not reach them (its cover clause (49) and the blocks of Claim 4.12);
2. under the irreflexive semantics, the classes $\mathcal C$ whose infinite members all have no infinite ascending chain and every infinite descending chain bounded below, such as the class containing only the reverse of $\omega + 1$; the source leaves the case of descending chains to the reader (p. 22).

A good expansion adds, from a source that settles them, reductions of an undecidable problem to satisfiability over such orders under these semantics.

## Sources

- D. Bresolin, A. Kurucz, E. Muñoz-Velasco, V. Ryzhikov, G. Sciavicco and M. Zakharyaschev, *Horn fragments of the Halpern–Shoham interval temporal logic*, ACM Transactions on Computational Logic 18(3), Article 22, 2017, doi:10.1145/3105909 (not read; unverified); read in arXiv:1604.03515v5, <https://arxiv.org/abs/1604.03515v5>, whose page numbers are used: Theorem 4.3 and its proof (pp. 22–28); §2, intervals with punctual ones included, the irreflexive, reflexive and arbitrary semantics and satisfiability in a class of linear orders (pp. 5–7); Theorems 3.5, 4.4 and 4.5 (pp. 11, 28 and 32).
