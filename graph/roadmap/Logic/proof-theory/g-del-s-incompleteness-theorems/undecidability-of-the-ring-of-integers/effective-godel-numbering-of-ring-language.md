# Effective Gödel numbering of the language of rings and its numerals

Let $\mathcal{L}_{\mathrm{ring}} = \{+, \cdot, 0, 1\}$ be the language of rings: binary function symbols $+$ and $\cdot$ and constant symbols $0$ and $1$, with equality, formulas being built from equations between terms with $\neg$, $\to$ and $\forall$ over the variables $v_0, v_1, v_2, \dots$. Define the closed $\mathcal{L}_{\mathrm{ring}}$-[terms](../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/terms-of-a-first-order-language.md) $t_n$ ($n \in \mathbb{N}$) recursively by $t_0 := 0$ and $t_{n+1} := t_n + 1$.

**Lemma.** There exists an injective coding $e \mapsto \ulcorner e \urcorner$ of the terms and formulas of $\mathcal{L}_{\mathrm{ring}}$ into $\mathbb{N}$ such that:

1. the coding is computable in both directions: the code $\ulcorner e \urcorner$ is computable from the syntactic structure of $e$, and from a natural number $n$ one can compute whether $n$ codes a term, a formula or a sentence and, when it does, recover that term, formula or sentence; in particular, the sets of codes of terms, of formulas and of sentences of $\mathcal{L}_{\mathrm{ring}}$ are [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md);
2. the numeral coding function $n \mapsto \ulcorner t_n \urcorner$ from $\mathbb{N}$ to $\mathbb{N}$ is computable;
3. negation and substitution of a closed term for a variable are computable on codes: there are computable functions $\mathrm{Neg} : \mathbb{N} \to \mathbb{N}$ and $\mathrm{Sub} : \mathbb{N}^3 \to \mathbb{N}$ such that $\mathrm{Neg}(\ulcorner \varphi \urcorner) = \ulcorner \neg \varphi \urcorner$ for every $\mathcal{L}_{\mathrm{ring}}$-formula $\varphi$, and $\mathrm{Sub}(\ulcorner \varphi \urcorner, \ulcorner x \urcorner, \ulcorner u \urcorner) = \ulcorner \varphi(u/x) \urcorner$ for every $\mathcal{L}_{\mathrm{ring}}$-formula $\varphi$, every variable $x$ and every closed $\mathcal{L}_{\mathrm{ring}}$-term $u$.

## Remarks

The source's claims beyond the statement above. Van den Dries defines a recursive sequence-number Gödel numbering for every finite first-order language $L$, proves computability of the sets of variable, term, atomic-formula, formula and sentence codes (Section 5.5, pp. 94–95, Lemmas 5.5.1 and 5.5.3(8)), states computability of the substitution function $\mathrm{Sub}$ (Lemma 5.5.2, p. 95, proved as an exercise), and proves computability of the numeral-code map for $S^a 0$ by primitive recursion (Section 5.6, Lemma 5.6.3, p. 98, using the primitive recursiveness of sequence operations in Section 5.3, Lemma 5.3.2, p. 86). The Open Logic Text constructs a prime-power coding of expressions and proves primitive recursiveness of the predicates for terms, closed terms, atomic formulas, formulas and sentences, of the numeral-code function for $0'\cdots'$ and of the substitution function $\mathrm{Subst}$ (Chapter 34, Sections 34.2–34.5, Example 34.4 and Propositions 34.5–34.11, pp. 537–542, with Proposition 34.9 left as an exercise). Koenigsmann codes $\mathcal{L}_{\mathrm{ring}}$-formulas directly by prime factorization and notes that each formula is effectively recoverable from its code (Section 1.2, p. 7 of the arXiv copy). The page reads computable predicates as predicates decidable by a multi-stack machine.

## Depends on

- [Terms of a first-order language](../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/terms-of-a-first-order-language.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Multi-stack decidable predicates are exactly the computable predicates](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md)

## Informally uses

- [Computable Pred range code Sentence](../../../model-theory/undecidable-theories/computable-pred-range-code-sentence.md)
- [Decode Sentence code Sentence](../../../model-theory/undecidable-theories/decode-sentence-code-sentence.md)

## Sources

- Lou van den Dries, *Mathematical Logic (Math 570) Lecture Notes*, Fall Semester 2007, <https://users.math.cas.cz/~jerabek/teaching/mathlog/vddries.pdf>: Section 5.3, Lemma 5.3.2, p. 86; Section 5.5, definition of Gödel numbers, Lemma 5.5.1, Lemma 5.5.2 and Lemma 5.5.3, pp. 94–95; Section 5.6, Lemma 5.6.3, p. 98.
- The Open Logic Project, *The Open Logic Text*, complete build, release 17052d6 (2026-11-30), <https://builds.openlogicproject.org/open-logic-complete.pdf>, CC BY 4.0: Chapter 34, Sections 34.2–34.5, Example 34.4 and Propositions 34.5–34.11, pp. 537–542.
- Jochen Koenigsmann, "Undecidability in Number Theory", in *Model Theory in Algebra, Analysis and Arithmetic*, Lecture Notes in Mathematics 2111, Springer, 2014, pp. 159–195, <https://doi.org/10.1007/978-3-642-54936-6_5> (not read; unverified); read as arXiv:1309.0441v1, <https://arxiv.org/abs/1309.0441v1>: Section 1.2, p. 7.
