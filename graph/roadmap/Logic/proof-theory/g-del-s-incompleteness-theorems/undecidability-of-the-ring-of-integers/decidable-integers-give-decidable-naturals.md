# If the theory of the integers is decidable, so is the theory of the natural numbers

Let $\mathcal{L}_{\mathrm{ring}} = \{+, \cdot, 0, 1\}$ be the language of rings: binary function symbols $+$ and $\cdot$ and constant symbols $0$ and $1$, with equality, formulas being built from equations between terms with $\neg$, $\to$ and $\forall$ over the variables $v_0, v_1, v_2, \dots$. Let $\mathcal{N} = (\mathbb{N}, +, \cdot, 0, 1)$ be the natural numbers $\mathbb{N} = \{0, 1, 2, \dots\}$ with their addition, multiplication, zero and one, and let $\operatorname{Th}(\mathcal{N})$ and $\operatorname{Th}(\mathbb{Z})$ be the [complete theories](../../../first-order-logic/theory-of-structure.md) of $\mathcal{N}$ and of $(\mathbb{Z}, +, \cdot, 0, 1)$: the sets of $\mathcal{L}_{\mathrm{ring}}$-sentences true in each.

**Lemma.** If $\operatorname{Th}(\mathbb{Z})$ is decidable, then $\operatorname{Th}(\mathcal{N})$ is decidable.

The page assumes that $\mathcal{L}_{\mathrm{ring}}$-sentences are coded by natural numbers through a coding computable in both directions: the code of a sentence is computable from the sentence, and from a number one can compute whether it codes a sentence and, if it does, the sentence. A theory is decidable when the set of codes of its sentences is [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source states this step in its proof of Corollary 1.3: were the theory of $\langle \mathbb{Z}; +, \cdot; 0, 1 \rangle$ decidable, the theory of $\mathcal{N}$ would be decidable, because an integer is a natural number exactly when it is a sum of four squares (Section 1.3, p. 9 of the copy read; credited paraphrase). It defines $\mathcal{N}$ as $\langle \mathbb{N}; +, \cdot; 0, 1 \rangle$, an $\mathcal{L}_{\mathrm{ring}}$-structure, at the start of Section 1 (p. 6), and codes formulas by prime factorization in Section 1.2 (p. 7). The page adds the coding assumption above in place of that particular coding, which is computable in both directions, and reads the source's algorithms, Turing machines (Section 1.1, pp. 6–7), as multi-stack machines.

## Depends on

- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Prime-factor coding of first-order ring formulas](prime-factor-coding-of-first-order-ring-formulas.md)

## Proof depends on

- [The natural numbers are exactly the sums of four squares of integers](natural-numbers-are-sums-of-four-integer-squares.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

The source's proof (p. 9) is one sentence. A good expansion adds pages, each resting on a source that proves it, for:

- relativization to a defined subset: if an $\mathcal{L}_{\mathrm{ring}}$-formula $S(x)$ defines, in an $\mathcal{L}_{\mathrm{ring}}$-structure, a subset that contains the values of $0$ and $1$ and is closed under $+$ and $\cdot$, and $\varphi^S$ is obtained from $\varphi$ by replacing each subformula $\forall v\, \psi$ by $\forall v\, (S(v) \to \psi)$, then a sentence $\varphi$ holds in the substructure on that subset if and only if $\varphi^S$ holds in the structure; with $S(x)$ saying that $x$ is a sum of four squares, the substructure of $(\mathbb{Z}, +, \cdot, 0, 1)$ is $\mathcal{N}$ by [the four-squares page](natural-numbers-are-sums-of-four-integer-squares.md);
- the computability of $\varphi \mapsto \varphi^S$ on codes, which with [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md) gives the lemma.

The leads are the Open Logic Text, which states the relativization property of first-order logic for a fresh predicate symbol (Definition 28.3, item 7, p. 417, and Remark 5, p. 418 of release 17052d6, <https://builds.openlogicproject.org/open-logic-complete.pdf>), and the two pages the lemma lists.

For the computability of $\varphi \mapsto \varphi^S$ on codes, [prime-factor coding of first-order ring formulas](prime-factor-coding-of-first-order-ring-formulas.md) supplies the sentence coding.

## Sources

- Jochen Koenigsmann, "Undecidability in Number Theory", in *Model Theory in Algebra, Analysis and Arithmetic*, Lecture Notes in Mathematics 2111, Springer, 2014, pp. 159–195, <https://doi.org/10.1007/978-3-642-54936-6_5>; read as arXiv:1309.0441v1, <https://arxiv.org/abs/1309.0441v1>, its only arXiv version, since the published copy could not be read: the proof of Corollary 1.3, Section 1.3, p. 9; the structure $\mathcal{N}$ and the language, Section 1, p. 6; the coding, Section 1.2, p. 7.
