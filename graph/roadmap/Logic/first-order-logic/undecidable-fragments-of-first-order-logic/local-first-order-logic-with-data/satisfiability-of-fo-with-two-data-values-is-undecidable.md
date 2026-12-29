# Satisfiability of first-order logic with two data values is undecidable

The satisfiability problem $\mathrm{DataSat}(\mathrm{dFO}, 2, \{{}_1{\sim}_1, {}_2{\sim}_2\})$ of first-order logic over [data structures](local-first-order-logic-with-data.md) is undecidable: no algorithm decides, given a finite set $\Sigma$ of unary predicates and a sentence $\varphi$ of $\mathrm{dFO}[2, \Sigma, \{{}_1{\sim}_1, {}_2{\sim}_2\}]$, whether some $2$-data structure over $\Sigma$, whose universe is finite and nonempty by definition, satisfies $\varphi$. The number $2$ of data values and the comparison symbols ${}_1{\sim}_1$ and ${}_2{\sim}_2$ are fixed; the input is $\Sigma$ and $\varphi$. The problem stays undecidable when the input is restricted to $\Sigma = \emptyset$.

The page assumes that unary predicates and variables are drawn from fixed countably infinite sets, that finite sets $\Sigma$ and sentences are coded by natural numbers through a Gödel numbering that is computable in both directions, and that an input $(\Sigma, \varphi)$ is coded by the pair of the codes under a computable pairing of natural numbers; a problem is *undecidable* when its set of codes of positive instances is not [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Depends on

- [Local first-order logic with data](local-first-order-logic-with-data.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

Dependencies not recorded.

## Expansion

No text read proves the result. The source states it without proof as its Theorem 2.2, citing Theorem 1 of Janiczak's paper, which shows that the first-order theory of two equivalence relations meeting in the identity is undecidable; that is a statement about the theory, not about finite structures. A good expansion adds a page stating that finite satisfiability of first-order logic over two equivalence relations is undecidable, taken from a text that proves it, and links it under Proof depends on.

## Sources

- B. Bollig, A. Sangnier and O. Stietel, "On the Satisfiability of Local First-Order Logics with Data", *Logical Methods in Computer Science* 20(3), 2024, paper 1, pp. 1:1–1:42, <https://doi.org/10.46298/lmcs-20(3:1)2024>; read as arXiv:2307.00831v4, <https://arxiv.org/abs/2307.00831v4>, which is the journal's typeset version with its page numbers: Section 2.2, the problem DataSat (p. 1:4), and Theorem 2.2 (p. 1:5).
- A. Janiczak, "Undecidability of some simple formalized theories", *Fundamenta Mathematicae* 40:131–139, 1953, <https://doi.org/10.4064/fm-40-1-131-139>, read in the publisher's scan, distributed under CC BY: Theorem 1 (p. 132), the undecidability of the first-order theory $\mathrm{T}_1$ of two equivalence relations whose intersection is the identity relation (Section 1, axioms (1)–(7)). The first source cites it for its Theorem 2.2; it concerns the theory, not satisfiability in finite structures.
