# Finite satisfiability of C² with two linear orders and their successors reduces to C² with two linear orders

Finite satisfiability of two-variable logic with counting over two linear orders and their successor relations, with no other binary symbols, many-one reduces to finite satisfiability over two linear orders with at most two further binary symbols.

**Lemma (Charatonik and Witkowski).** Let $<_1$, $+1_1$, $<_2$, $+1_2$ be distinct binary predicate symbols. For a finite structure in which $<_i$ is a [strict total order](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/strict-total-orders/strict-total-order.md), the successor relation of $<_i$ is the set of pairs $(a, b)$ with $a <_i b$ such that no element $c$ satisfies $a <_i c$ and $c <_i b$.

- Let $L_1$ be the set of [C²](two-variable-logic-and-its-counting-extension.md) sentences whose symbols are $<_1$, $+1_1$, $<_2$, $+1_2$ and unary predicate symbols, the sentences of $\mathrm{C}^2(*, 0, \{<_1, +1_1, <_2, +1_2\})$, and let $S_1 \subseteq L_1$ be the set of those that have a finite model in which, for $i = 1, 2$, $<_i$ is a strict total order and $+1_i$ is its successor relation.
- Let $L_2$ be the set of C² sentences whose symbols are $<_1$, $<_2$, unary predicate symbols and at most two further binary predicate symbols, the sentences of $\mathrm{C}^2(*, 2, \{<_1, <_2\})$, and let $S_2 \subseteq L_2$ be the set of those that have a finite model in which $<_1$ and $<_2$ are strict total orders and the other symbols are interpreted arbitrarily.

Then $S_1$ is [many-one reducible](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md) to $S_2$: there is a map $f \colon L_1 \to L_2$ such that $\varphi \in S_1$ if and only if $f(\varphi) \in S_2$ for every $\varphi \in L_1$, and a multi-stack machine computes the code of $f(\varphi)$ from the code of $\varphi$.

The page assumes that the unary predicate symbols are taken from a fixed set $\{U_0, U_1, \dots\}$ and the further binary predicate symbols from a fixed set $\{R_0, R_1, \dots\}$, one for each natural number, and that sentences are coded by natural numbers through a standard Gödel numbering, primitive recursive in both directions.

## Remarks

The source states Corollary 3.2 (p. 4) directly after Lemma 3.1 and its proof, in two sentences: the finite satisfiability problem of $\mathrm{C}^2(*, *, \{<, +1\})$ has a linear-time reduction to that of $\mathrm{C}^2(*, *, \{<\})$, and the finite satisfiability problem of $\mathrm{C}^2(*, 0, \{<_1, +1_1, <_2, +1_2\})$ has a linear-time reduction to that of $\mathrm{C}^2(*, 2, \{<_1, <_2\})$. In its notation $\mathrm{C}^2(\#_u, \#_b, I)$ for logics (p. 3), $\#_u$ and $\#_b$ are the numbers of unary and of binary symbols a formula may use, each a natural number or $*$ for no bound, $I$ is the signature formed by the distinguished binary symbols, and $\#_b$ does not count the symbols of $I$; accordingly, $\mathrm{C}^2(*, 2, \{<_1, <_2\})$ has arbitrarily many unary symbols and at most four binary ones, of which two are interpreted as linear orders (p. 3).

The page states the second sentence of the corollary as a many-one reduction computed by a multi-stack machine, and leaves out the source's linear bound on the running time of the reduction. It adds the sets of symbols and the coding of sentences, which the source does not fix.

## Depends on

- [Two-variable logic and its counting extension](two-variable-logic-and-its-counting-extension.md)
- [Strict total order](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/strict-total-orders/strict-total-order.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [C² defines the successor relation of a finite linear order](c2-defines-the-successor-of-a-linear-order.md)

## Sources

- W. Charatonik and P. Witkowski, "Two-variable logic with counting and a linear order", *Logical Methods in Computer Science* 12(2:8), 2016, pp. 1–31, doi:[10.2168/LMCS-12(2:8)2016](https://doi.org/10.2168/LMCS-12(2:8)2016); read in the journal's PDF, which is the file of [arXiv:1604.06038v2](https://arxiv.org/abs/1604.06038v2) and carries the journal's page numbers: Section 2, p. 3 (the logics $\mathrm{C}^2(\#_u, \#_b, I)$), Lemma 3.1, pp. 3–4, and Corollary 3.2, p. 4.
