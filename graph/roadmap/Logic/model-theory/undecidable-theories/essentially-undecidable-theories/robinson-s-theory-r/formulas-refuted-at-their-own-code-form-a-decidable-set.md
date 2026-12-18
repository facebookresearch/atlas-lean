# Formulas refuted at their own code by a decidable extension form a decidable set

Let $L$ be a first-order language, fix a variable $x$, let $T$ be a [theory](../essentially-undecidable-theory.md) in $L$, and let $\sigma = (t_n)_{n \in \mathbb N}$ be a [sequence of numerals](sequence-of-numerals-of-a-theory.md) of $T$ whose code $\ulcorner t_n \urcorner$ is a computable function of $n$. Let $S$ be a decidable extension of $T$ in $L$. Then the set

$$P_S = \{\, n \in \mathbb N : n = \ulcorner \varphi \urcorner \text{ for a formula } \varphi \text{ of } L \text{ with no free variable other than } x \text{ such that } S \vdash \neg \varphi(t_n) \,\}$$

is [decidable by a multi-stack machine](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md). Here $\varphi(t_n)$ is the sentence obtained from $\varphi$ by substituting $t_n$ for the free occurrences of $x$, and $S \vdash$ means that $S$ [proves](../../../../first-order-logic/first-order-natural-deduction/provable.md) it.

The page assumes that the terms and formulas of $L$ are coded by natural numbers, $\ulcorner e \urcorner$ being the code of $e$, through a coding computable in both directions: the code of a term or formula is computable from it, and from a number one can compute whether it codes a term or a formula and, if it does, which one. Decidability of $S$ refers to the codes of its theorems.

## Remarks

The source's claims beyond the statement above. The source states this as the first step of its proof of Proposition 2.3, for a theory $T$ with a recursive sequence of numerals (p. 7). It calls a sequence of numerals recursive when the term $\underline n$ can be computed from $n$, and mentions this as a desirable condition that its definition leaves out (p. 7). The source fixes no coding; the page adds it, and reads computing the term $t_n$ as computing its code, and a recursive predicate as one decidable by a multi-stack machine.

## Depends on

- [Essentially undecidable theory](../essentially-undecidable-theory.md)
- [Sequence of numerals of a theory](sequence-of-numerals-of-a-theory.md)
- [Provability from a set of formulas](../../../../first-order-logic/first-order-natural-deduction/provable.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Multi-stack decidable predicates are exactly the computable predicates](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md)
- [Computable predicates are closed under computable precomposition](../../../../../TheoryOfComputation/models-of-computation-and-computability/degrees-and-hierarchies/arithmetical-hierarchy/computable-pred-comp.md)
- [Decidable predicates are closed under conjunction](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/and-3.md)

## Sources

- E. Jeřábek, "Recursive functions and existentially closed structures", *Journal of Mathematical Logic* 20(1):2050002, 2020, doi:10.1142/S0219061320500026; read as [arXiv:1710.09864v2](https://arxiv.org/abs/1710.09864v2) (23 July 2019), whose listing says it is to appear in that journal; the publisher's version could not be read, so the page numbers are those of the arXiv copy: Section 2.2, the remarks after Definition 2.2 and the proof of Proposition 2.3, p. 7.
