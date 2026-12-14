# Finite satisfiability of C² with two linear orders is undecidable

Finite satisfiability is undecidable for two-variable logic with counting over finite structures with two strict linear orders, arbitrarily many unary predicates and at most two further binary predicates.

**Theorem (Charatonik and Witkowski).** Let $<_1$ and $<_2$ be distinct binary predicate symbols. Let $L_*$ be the set of [C²](two-variable-logic-and-its-counting-extension.md) sentences whose symbols are $<_1$, $<_2$, unary predicate symbols and further binary predicate symbols, the sentences of $\mathrm{C}^2(*, *, \{<_1, <_2\})$, and let $L_2 \subseteq L_*$ be the set of those that use at most two binary predicate symbols besides $<_1$ and $<_2$, the sentences of $\mathrm{C}^2(*, 2, \{<_1, <_2\})$. A sentence is *finitely satisfiable* here when it has a finite model in which $<_1$ and $<_2$ are [strict total orders](../../../../Order/ordered-sets/strict-total-orders/strict-total-order.md) and the other symbols are interpreted arbitrarily. Then:

1. the set of finitely satisfiable sentences of $L_*$ is not decidable; and
2. the set of finitely satisfiable sentences of $L_2$ is not decidable.

The page assumes that the unary predicate symbols are taken from a fixed set $\{U_0, U_1, \dots\}$ and the further binary predicate symbols from a fixed set $\{R_0, R_1, \dots\}$, one for each natural number, and that sentences are coded by natural numbers through a standard Gödel numbering, primitive recursive in both directions. A set of sentences is *decidable* when the set of codes of its members is [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source states: "**Corollary 3.3.** Finite satisfiability problem of $\mathrm{C}^2(*, *, \{<_1, <_2\})$ is undecidable. This remains true even for $\mathrm{C}^2(*, 2, \{<_1, <_2\})$." (p. 4), after "Since $\mathrm{FO}^2(*, 0, \{<_1, +1_1, <_2, +1_2\})$, i. e., the two-variable logic with two linear orders and their corresponding successors, is undecidable [21], we have the following conclusion." (p. 4). It reads linear orders as strict ones: "for a linear order $\leq$ we write $a < b$ iff $a \leq b$ and $a \neq b$. In the rest of the paper by a linear order we mean the relation $<$ rather than $\leq$." (p. 3), and "The logic $\mathrm{C}^2(*, 2, \{<_1, <_2\})$ allows an arbitrary number of unary and at most 4 binary symbols, two of them are interpreted as linear orders." (p. 3).

The page adds the sets of symbols and the coding of sentences, which the source does not fix.

The source's claims beyond the statement above. "In the case of one linear order it is NExpTime-complete, even in the presence of the successor relation. Surprisingly, the complexity of the problem explodes when we add one binary symbol more: $\mathrm{C}^2$ with one linear order and in the presence of other binary predicate symbols is equivalent, under elementary reductions, to the emptiness problem for multicounter automata." (abstract, p. 1); "A surprising result is that when we add one more binary predicate symbol, the complexity of the problem explodes: the finite satisfiability problem for $\mathrm{C}^2$ with one linear order and in the presence of one more binary predicate symbol is equivalent, under elementary reductions, to the emptiness problem for multicounter automata. Thus it is decidable, but as complex as the reachability problem for vector addition systems." (Section 1, p. 2).

## Depends on

- [Two-variable logic and its counting extension](two-variable-logic-and-its-counting-extension.md)
- [Strict total order](../../../../Order/ordered-sets/strict-total-orders/strict-total-order.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Finite satisfiability of FO² with two linear orders and their successors is undecidable](finite-satisfiability-of-fo2-with-two-orders-and-successors.md)
- [Finite satisfiability of C² with two linear orders and their successors reduces to C² with two linear orders](c2-with-two-successors-reduces-to-two-orders.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- W. Charatonik and P. Witkowski, "Two-variable logic with counting and a linear order", *Logical Methods in Computer Science* 12(2:8), 2016, pp. 1–31, doi:[10.2168/LMCS-12(2:8)2016](https://doi.org/10.2168/LMCS-12(2:8)2016); read in the journal's PDF, which is the file of [arXiv:1604.06038v2](https://arxiv.org/abs/1604.06038v2) and carries the journal's page numbers: the abstract, p. 1, Section 1, p. 2, Section 2, p. 3 (the logics $\mathrm{C}^2(\#_u, \#_b, I)$ and the strict reading of linear orders), and Section 3, pp. 3–4 (Lemma 3.1, Corollary 3.2, and Corollary 3.3 with the sentence before it).
