# Computable relations are definable in the standard model of arithmetic

Let $\mathcal{L}_A$ be the language of arithmetic: a constant symbol $0$, a one-place function symbol ${}'$, two-place function symbols $+$ and $\times$, and a two-place relation symbol $<$, with equality. Let $\mathfrak{N}$ be the standard model of arithmetic: the $\mathcal{L}_A$-structure with domain $\mathbb{N} = \{0, 1, 2, \dots\}$ in which $0$ denotes zero, ${}'$ the successor $n \mapsto n + 1$, $+$ and $\times$ addition and multiplication, and $<$ the usual order. For $n \in \mathbb{N}$, the numeral $\overline{n}$ is the term $0'\cdots'$ with $n$ tick marks. A relation $R \subseteq \mathbb{N}^k$ is *definable in* $\mathfrak{N}$ if there is an $\mathcal{L}_A$-formula $\varphi(x_1, \dots, x_k)$ such that for all $n_1, \dots, n_k \in \mathbb{N}$, $R(n_1, \dots, n_k)$ holds if and only if $\mathfrak{N} \models \varphi(\overline{n}_1, \dots, \overline{n}_k)$. A relation is *computable* if its characteristic function is computable.

**Theorem.** Every computable relation $R \subseteq \mathbb{N}^k$ is definable in $\mathfrak{N}$.

The page reads a computable relation as a relation on $\mathbb{N}^k$ that is [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source gives the definition above as Definition 37.11 and the theorem as Lemma 37.12 (Section 37.9, p. 597), and derives the lemma from the representability in $\mathbf{Q}$ of every computable relation (same page). Its language of arithmetic (Section 33.2, p. 527), standard model (Definition 33.2, pp. 527–528), numerals (Section 35.1, p. 556) and computable relations (Section 30.1, p. 451, and Definition 30.7, p. 458) are those used above. The page adds the reading of computable relations as relations decidable by a multi-stack machine.

Koenigsmann's survey uses the result for functions in the language of rings $\{+, \cdot, 0, 1\}$: in its sketch of the undecidability of the theory of $(\mathbb{N}, +, \cdot, 0, 1)$ it asserts that two functions computed from a hypothetical decision machine have defining formulas, because Turing programs are given in a first-order way (Section 1.3, p. 8 of arXiv:1309.0441v1; credited paraphrase).

## Depends on

- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Multi-stack decidable predicates are exactly the computable predicates](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md)
- [Computable relations are representable in Q](computable-relations-are-representable-in-q.md)
- [A formula representing a relation in Q defines it in the standard model](representation-in-q-gives-definability.md)

## Sources

- The Open Logic Project, *The Open Logic Text*, release `17052d6` (2026), CC BY 4.0, text sources: [representability of computable relations](https://github.com/OpenLogicProject/OpenLogic/blob/17052d6/content/incompleteness/representability-in-q/representing-relations.tex#L24-L56), lines 24–27 and 38–56; [definability in the standard model and the proof of the first lemma](https://github.com/OpenLogicProject/OpenLogic/blob/17052d6/content/incompleteness/incompleteness-provability/tarski-thm.tex#L22-L44), lines 22–44.
- The Open Logic Project, *The Open Logic Text*, complete build, release 17052d6 (2026-11-30), <https://builds.openlogicproject.org/open-logic-complete.pdf>, CC BY 4.0: Section 37.9, Definition 37.11 and Lemma 37.12 with its proof, p. 597; the language of arithmetic and Definition 33.2, Section 33.2, pp. 527–528; numerals and the axioms of $\mathbf{Q}$, Section 35.1, p. 556; computable relations, Section 30.1, p. 451, and Definition 30.7, p. 458; Theorems 35.27 and 35.29, pp. 570–571.
- Jochen Koenigsmann, "Undecidability in Number Theory", in *Model Theory in Algebra, Analysis and Arithmetic*, Lecture Notes in Mathematics 2111, Springer, 2014, pp. 159–195, <https://doi.org/10.1007/978-3-642-54936-6_5>; read as arXiv:1309.0441v1, <https://arxiv.org/abs/1309.0441v1>, its only arXiv version, since the published copy could not be read: Section 1.3, p. 8.
