# Computable relations are definable in the standard model of arithmetic

Let $\mathcal{L}_A$ be the language of arithmetic: a constant symbol $0$, a one-place function symbol ${}'$, two-place function symbols $+$ and $\times$, and a two-place relation symbol $<$, with equality. Let $\mathfrak{N}$ be the standard model of arithmetic: the $\mathcal{L}_A$-structure with domain $\mathbb{N} = \{0, 1, 2, \dots\}$ in which $0$ denotes zero, ${}'$ the successor $n \mapsto n + 1$, $+$ and $\times$ addition and multiplication, and $<$ the usual order. For $n \in \mathbb{N}$, the numeral $\overline{n}$ is the term $0'\cdots'$ with $n$ tick marks. A relation $R \subseteq \mathbb{N}^k$ is *definable in* $\mathfrak{N}$ if there is an $\mathcal{L}_A$-formula $\varphi(x_1, \dots, x_k)$ such that for all $n_1, \dots, n_k \in \mathbb{N}$, $R(n_1, \dots, n_k)$ holds if and only if $\mathfrak{N} \models \varphi(\overline{n}_1, \dots, \overline{n}_k)$. A relation is *computable* if its characteristic function is computable.

**Theorem.** Every computable relation $R \subseteq \mathbb{N}^k$ is definable in $\mathfrak{N}$.

The page reads a computable relation as a relation on $\mathbb{N}^k$ that is [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source states: "Definition 37.11. A relation $R(x_1, \ldots, x_k)$ of natural numbers is *definable* in $\mathfrak{N}$ if and only if there is a formula $\varphi(x_1, \ldots, x_k)$ in the language of arithmetic such that for every $n_1, \ldots, n_k$, $R(n_1, \ldots, n_k)$ if and only if $\mathfrak{N} \models \varphi(\overline{n}_1, \ldots, \overline{n}_k)$." and "Lemma 37.12. Every computable relation is definable in $\mathfrak{N}$." (Section 37.9, p. 597), with the proof "It is easy to check that the formula representing a relation in **Q** defines the same relation in $\mathfrak{N}$." (p. 597). Its language is given by "$\mathcal{L}_A$ contains a single two-place predicate symbol $<$, a single constant symbol $0$, one one-place function symbol ${}'$, and two two-place function symbols $+$ and $\times$." (Section 33.2, p. 527), its standard model by Definition 33.2 (pp. 527–528), its numerals by "For each natural number $n$, define the numeral $\overline{n}$ to be the term $0^{''\ldots'}$ where there are $n$ tick marks in all." (Section 35.1, p. 556), and its computable relations by "Similarly, a relation $R(x_0, \ldots, x_{k-1})$ is computable if and only if its characteristic function is." (Definition 30.7, p. 458), with "If $f$ is total we will simply say that $f$ is computable. A relation $R$ with computable characteristic function $\chi_R$ is also called computable." (Section 30.1, p. 451), a function being partial computable "if it can be computed in some model of computation" (p. 451). The page adds the reading of computable relations as relations decidable by a multi-stack machine.

Koenigsmann's survey uses the result for functions in the language of rings $\{+, \cdot, 0, 1\}$: in its sketch of the undecidability of the theory of $(\mathbb{N}, +, \cdot, 0, 1)$ it asserts that two functions computed from a hypothetical decision machine have defining formulas, because Turing programs are given in a first-order way (Section 1.3, p. 8 of arXiv:1309.0441v1; credited paraphrase).

## Depends on

- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

The source proves the theorem in one sentence, from the representability in Robinson's arithmetic $\mathbf{Q}$ of every computable relation and from $\mathfrak{N} \models \mathbf{Q}$. A good expansion adds pages, each resting on a source that proves it, for: the representability in $\mathbf{Q}$ of every computable relation, in $\mathcal{L}_A$ and for the eight axioms of $\mathbf{Q}$ of Section 35.1 (p. 556), whose last defines $<$ (the source's Theorem 35.29, p. 571, with Theorem 35.27, p. 570, for functions); and the passage from a formula that represents a relation in $\mathbf{Q}$ to a formula that defines it in $\mathfrak{N}$, which uses that $\mathfrak{N}$ is a model of $\mathbf{Q}$ (p. 558). The graph has [Robinson's arithmetic Q](../../../first-order-logic/peano-arithmetic-and-robinson-s-q/qtheory.md) and [The natural numbers are a model of Q](../../../first-order-logic/peano-arithmetic-and-robinson-s-q/nat-models-q.md) in the language $\{0, S, +, \cdot\}$ with seven axioms and no symbol $<$; the expansion states the steps in that language or adds the translation. Another lead is the [Davis–Putnam–Robinson–Matiyasevich theorem](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md), which gives every recursively enumerable set of natural numbers a Diophantine definition.

## Sources

- The Open Logic Project, *The Open Logic Text*, complete build, release 17052d6 (2026-11-30), <https://builds.openlogicproject.org/open-logic-complete.pdf>, CC BY 4.0: Section 37.9, Definition 37.11 and Lemma 37.12 with its proof, p. 597; the language of arithmetic and Definition 33.2, Section 33.2, pp. 527–528; numerals and the axioms of $\mathbf{Q}$, Section 35.1, p. 556; computable relations, Section 30.1, p. 451, and Definition 30.7, p. 458; Theorems 35.27 and 35.29, pp. 570–571.
- Jochen Koenigsmann, "Undecidability in Number Theory", in *Model Theory in Algebra, Analysis and Arithmetic*, Lecture Notes in Mathematics 2111, Springer, 2014, pp. 159–195, <https://doi.org/10.1007/978-3-642-54936-6_5>; read as arXiv:1309.0441v1, <https://arxiv.org/abs/1309.0441v1>, its only arXiv version, since the published copy could not be read: Section 1.3, p. 8.
