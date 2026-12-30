# Essentially undecidable theory

Let $L$ be a first-order language. A *theory* in $L$ is a set $T$ of sentences of $L$, and its *theorems* are the sentences of $L$ that $T$ [proves](../../../first-order-logic/first-order-natural-deduction/provable.md). A theory $S$ in $L$ is an *extension* of $T$ when every theorem of $T$ is a theorem of $S$. A theory is [consistent](../../../first-order-logic/g-del-s-completeness-theorem/consistent.md) when it does not prove $\bot$; it is *decidable* when the set of codes of its theorems is [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), and *undecidable* otherwise. A theory $T$ in $L$ is *essentially undecidable* when every consistent extension of $T$ in $L$ is undecidable.

The page assumes that the sentences of $L$ are coded by natural numbers through an injective coding whose decoding is primitive recursive: the function that sends a number $n$ to $0$ when $n$ codes no sentence, and to $c+1$ when $n$ decodes to a sentence whose code is $c$, is primitive recursive.

## Remarks

The source's claims beyond the statement above. Murwanashyaka, Pakhomov and Visser give this definition, with the extensions taken in the language of the theory (p. 1161). Their theories are, by default, one-sorted, recursively enumerable and in a finite signature, and their results concern theories as sets of theorems (p. 1161). Jeřábek describes essential undecidability likewise, as undecidability of every consistent extension, and credits the notion to Tarski, Mostowski and Robinson, *Undecidable Theories* (p. 1). He takes theories to be sets of sentences of a fixed language that are closed under deduction, a theory presented by axioms standing for the deductive closure of its axioms (p. 3). He works in a first-order logic that allows empty models (p. 3).

## Sources

- J. Murwanashyaka, F. Pakhomov and A. Visser, "There are no minimal essentially undecidable theories", *Journal of Logic and Computation* 34(6):1159–1171, 2024, doi:10.1093/logcom/exad005; read in the publisher's version, with its page numbers: Section 2, p. 1161.
- E. Jeřábek, "Recursive functions and existentially closed structures", *Journal of Mathematical Logic* 20(1):2050002, 2020, doi:10.1142/S0219061320500026; read as [arXiv:1710.09864v2](https://arxiv.org/abs/1710.09864v2) (23 July 2019), whose listing says it is to appear in that journal; the publisher's version could not be read, so the page numbers are those of the arXiv copy: Section 1, p. 1, and Section 2.1, p. 3.
