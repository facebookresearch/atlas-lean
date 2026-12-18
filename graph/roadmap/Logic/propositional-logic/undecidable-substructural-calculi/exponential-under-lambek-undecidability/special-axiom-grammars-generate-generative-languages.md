# Lambek grammars with special non-logical axioms generate the languages of generative grammars

Let $G$ be an [unrestricted grammar](../../../../TheoryOfComputation/automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/context-sensitive-grammars/csgrammar.md) with terminal alphabet $\Sigma$, nonterminal alphabet $N$ and initial nonterminal $s$, all of whose productions have the form $x \to y_1 y_2$ or $x_1 x_2 \to y$ with $x, y, x_i, y_i \in N \cup \Sigma$. Then there are a set $\mathcal A$ of special non-logical axioms, a type $H$ and a finite relation $\triangleleft$ between right-division types and letters of $\Sigma$ such that the [language](../../../../TheoryOfComputation/automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/context-sensitive-grammars/language.md) of $G$ consists exactly of the words $a_1 \cdots a_n$ over $\Sigma$ for which there are types $A_1, \ldots, A_n$ with $A_i \triangleleft a_i$ for each $i$ and $\mathbf L_/ + \mathcal A \vdash A_1, \ldots, A_n \to H$, in [the Lambek calculus with special non-logical axioms](lambek-calculus-with-special-non-logical-axioms.md).

## Depends on

- [Unrestricted grammar](../../../../TheoryOfComputation/automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/context-sensitive-grammars/csgrammar.md)
- [Language of an unrestricted grammar](../../../../TheoryOfComputation/automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/context-sensitive-grammars/language.md)
- [The Lambek calculus with special non-logical axioms](lambek-calculus-with-special-non-logical-axioms.md)

## Proof depends on

None.

## Expansion

- Prove that for every unrestricted grammar $G$ with terminal alphabet $\Sigma$ all of whose productions have the form $x \to y_1 y_2$ or $x_1 x_2 \to y$ there are a set $\mathcal A$ of special non-logical axioms, a type $H$ and a finite relation $\triangleleft$ between right-division types and letters of $\Sigma$ such that the language of $G$ consists exactly of the words $a_1 \cdots a_n$ with types $A_i \triangleleft a_i$ and $\mathbf L_/ + \mathcal A \vdash A_1, \ldots, A_n \to H$ (used without proof in Kanovich, Kuznetsov and Scedrov, Theorem 9, citing Buszkowski, *Some decision problems in the theory of syntactic categories*).

## Sources

- M. Kanovich, S. Kuznetsov and A. Scedrov, "Reconciling Lambek's restriction, cut-elimination and substitution in the presence of exponential modalities", *Journal of Logic and Computation* 30(1):239–256, 2020, <https://doi.org/10.1093/logcom/exaa010>; numbers from arXiv:1608.02254v2, <https://arxiv.org/abs/1608.02254v2>: Section 8 (generative grammars with rules $x \to y_1 y_2$ and $x_1 x_2 \to y$, Lambek grammars with non-logical axioms, and Theorem 9).
