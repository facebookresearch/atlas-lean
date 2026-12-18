# The first-order theory of the ring of integers is undecidable

Let $\mathcal{L}_{\mathrm{ring}} = \{+, \cdot, 0, 1\}$ be the language of rings: binary function symbols $+$ and $\cdot$ and constant symbols $0$ and $1$, with equality, formulas being built from equations between terms with $\neg$, $\to$ and $\forall$ over the variables $v_0, v_1, v_2, \dots$. Let $\operatorname{Th}(\mathbb{Z})$ be the [complete theory](../../../first-order-logic/theory-of-structure.md) of the structure $(\mathbb{Z}, +, \cdot, 0, 1)$ of the integers with their addition, multiplication, zero and one: the set of $\mathcal{L}_{\mathrm{ring}}$-sentences true in it.

**Theorem.** $\operatorname{Th}(\mathbb{Z})$ is undecidable: no algorithm decides, for every $\mathcal{L}_{\mathrm{ring}}$-sentence $\alpha$, whether $\alpha$ holds in $(\mathbb{Z}, +, \cdot, 0, 1)$.

The page assumes that $\mathcal{L}_{\mathrm{ring}}$-sentences are coded by natural numbers through a coding computable in both directions: the code of a sentence is computable from the sentence, and from a number one can compute whether it codes a sentence and, if it does, the sentence. Undecidable means that the set of codes of the sentences in $\operatorname{Th}(\mathbb{Z})$ is not [decidable by a multi-stack machine](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source states the theorem as Corollary 1.3, for the theory of $\langle \mathbb{Z}; +, \cdot; 0, 1 \rangle$, and proves it by contradiction from its Theorem 1.1, the undecidability of the theory of the natural numbers in the same language: a decision procedure for the theory of the integers would give one for the theory of the natural numbers, which are the integers that are sums of four squares (Section 1.3, p. 9 of the copy read; credited paraphrase). It fixes the language $\mathcal{L}_{\mathrm{ring}} = \{+, \cdot; 0, 1\}$ at the start of Section 1 (p. 6), and in Section 1.2 (p. 7) it builds formulas from the alphabet $+, \cdot, 0, 1, \doteq, (, ), \neg, \to, \forall, v, {}'$, writing the variable $v_n$ as $v$ followed by $n$ primes, gives each symbol a distinct positive integer and codes a formula by prime factorization, so that the formula can be recovered from its code. The page adds the coding assumption above in place of that particular coding, which is computable in both directions, and reads the source's algorithms, Turing machines (Section 1.1, pp. 6–7), as multi-stack machines.

## Depends on

- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The first-order theory of the natural numbers in the language of rings is undecidable](natural-numbers-have-undecidable-theory.md)
- [If the theory of the integers is decidable, so is the theory of the natural numbers](decidable-integers-give-decidable-naturals.md)

## Sources

- Jochen Koenigsmann, "Undecidability in Number Theory", in *Model Theory in Algebra, Analysis and Arithmetic*, Lecture Notes in Mathematics 2111, Springer, 2014, pp. 159–195, <https://doi.org/10.1007/978-3-642-54936-6_5>; read as arXiv:1309.0441v1, <https://arxiv.org/abs/1309.0441v1>, its only arXiv version, since the published copy could not be read: Corollary 1.3 and its proof, Section 1.3, p. 9; the language, Section 1, p. 6; the coding, Section 1.2, p. 7.
