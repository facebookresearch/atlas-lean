# Essentially undecidable theory

Let $L$ be a first-order language. A *theory* in $L$ is a set $T$ of sentences of $L$, and its *theorems* are the sentences of $L$ that $T$ [proves](../../../first-order-logic/first-order-natural-deduction/provable.md). A theory $S$ in $L$ is an *extension* of $T$ when every theorem of $T$ is a theorem of $S$. A theory is [consistent](../../../first-order-logic/g-del-s-completeness-theorem/consistent.md) when it does not prove $\bot$; it is *decidable* when the set of codes of its theorems is [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), and *undecidable* otherwise. A theory $T$ in $L$ is *essentially undecidable* when every consistent extension of $T$ in $L$ is undecidable.

The page assumes that the sentences of $L$ are coded by natural numbers through a coding computable in both directions: the code of a sentence is computable from the sentence, and from a number one can compute whether it codes a sentence and, if it does, the sentence.

## Remarks

Murwanashyaka, Pakhomov and Visser define: "A theory is essentially undecidable iff all its consistent extensions in the same language are undecidable." (p. 1161). Jeřábek describes "essential undecidability, meaning that all consistent extensions of the theory are undecidable. This notion was isolated by Tarski, Mostowski, and Robinson [12]." (p. 1), where [12] is *Undecidable Theories*, and takes "A theory is a deductively closed set of sentences in a particular language." with "We will often consider theories specified by a set of axioms, in which case the theory is taken to be their deductive closure" (p. 3). The page reads a set of sentences through its theorems, as the second source does. Neither source fixes a coding of sentences; the page adds it.

## Depends on

- [Provability from a set of formulas](../../../first-order-logic/first-order-natural-deduction/provable.md)
- [Consistent set of formulas](../../../first-order-logic/g-del-s-completeness-theorem/consistent.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- J. Murwanashyaka, F. Pakhomov and A. Visser, "There are no minimal essentially undecidable theories", *Journal of Logic and Computation* 34(6):1159–1171, 2024, doi:10.1093/logcom/exad005; read in the publisher's version, with its page numbers: Section 2, p. 1161.
- E. Jeřábek, "Recursive functions and existentially closed structures", *Journal of Mathematical Logic* 20(1):2050002, 2020, doi:10.1142/S0219061320500026; read as [arXiv:1710.09864v2](https://arxiv.org/abs/1710.09864v2) (23 July 2019), whose listing says it is to appear in that journal; the publisher's version could not be read, so the page numbers are those of the arXiv copy: Section 1, p. 1, and Section 2.1, p. 3.
