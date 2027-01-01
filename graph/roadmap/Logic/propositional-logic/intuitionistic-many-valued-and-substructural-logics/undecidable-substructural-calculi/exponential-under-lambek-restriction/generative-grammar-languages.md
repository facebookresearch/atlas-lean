# Lambek grammars with special non-logical axioms generate the languages of generative grammars

**Theorem (Buszkowski).** Let $G$ be an [unrestricted grammar](../../../../../TheoryOfComputation/automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/context-sensitive-grammars/csgrammar.md) with a finite nonempty terminal alphabet $\Sigma$ and a finite nonterminal alphabet $N$, each of whose productions has the form $x \to y_1 y_2$ or $x_1 x_2 \to y$ with $x, y, x_1, x_2, y_1, y_2 \in N \cup \Sigma$; the source calls such grammars generative. Then some [$\mathbf{L}_{/}$-grammar](lambek-grammars-with-special-axioms.md) over $\Sigma$ whose set of special non-logical axioms is finite has the same language as $G$, the [language of $G$](../../../../../TheoryOfComputation/automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/context-sensitive-grammars/language.md) being the set of words over $\Sigma$ that $G$ derives from its initial nonterminal.

## Depends on

- [The Lambek calculus with special non-logical axioms](special-nonlogical-axioms.md)
- [Lambek grammars with special non-logical axioms](lambek-grammars-with-special-axioms.md)
- [Unrestricted grammar](../../../../../TheoryOfComputation/automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/context-sensitive-grammars/csgrammar.md)
- [Language of an unrestricted grammar](../../../../../TheoryOfComputation/automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/context-sensitive-grammars/language.md)

## Proof depends on

- [Cut is admissible in the Lambek calculus with special non-logical axioms](cut-admissibility-for-special-axioms.md): passing between Buszkowski's rules and axioms with cut.

## Expansion

The source gives no proof and credits the theorem to Buszkowski's 1982 paper, its reference [19]. Buszkowski's 2005 account proves the corresponding representation for the Lambek calculus with product, extended by finitely many axioms with cut as a rule. For a grammar whose productions between nonterminals have the forms $p \to q$, $p \to q r$ and $p q \to r$ and whose lexical rules assign nonterminals to letters, it takes the axioms $q \to p$, $q \bullet r \to p$ and $r \to p \bullet q$ for these productions, shows that a nonterminal $p_0$ rewrites to $p_1 \cdots p_n$ exactly when $p_1, \ldots, p_n \to p_0$ is derivable from them (Lemma 4, p. 12), and obtains a categorial grammar with the same language (Theorem 3, p. 13). The account notes that each axiom $q \bullet r \to p$ can be replaced by the equivalent $q, r \to p$, and states that the 1982 paper replaces the axioms $r \to p \bullet q$ by finitely many product-free axioms of the forms $p' \to r' / q'$ and $p' / q' \to r'$ that yield the same derivable sequents $p_1, \ldots, p_n \to p$ between primitive types (p. 13). A good expansion links pages for the representation with product, for this replacement, and for the passage between the grammars above and grammars with lexical rules.

## Sources

- M. Kanovich, S. Kuznetsov and A. Scedrov, *Reconciling Lambek's restriction, cut-elimination and substitution in the presence of exponential modalities*, Journal of Logic and Computation 30(1) (2020) 239–256, <https://doi.org/10.1093/logcom/exaa010> (not read; unverified). Read as arXiv:1608.02254v2, <https://arxiv.org/abs/1608.02254v2>, whose numbering is used: §8, p. 16 (generative grammars with the two forms of productions and their languages, which are exactly the recursively enumerable languages without the empty word) and p. 17 (Theorem 9, credited to Buszkowski's 1982 paper, its reference [19]).
- W. Buszkowski, *Lambek calculus with nonlogical axioms*, in *Language and Grammar* (C. Casadio et al., eds.), CSLI Lecture Notes 168, 2005, pp. 77–93. Read as the author's copy, <https://buszko.web.amu.edu.pl/NONLOG1.pdf>, whose page numbers are used: §2, pp. 7–8 (categorial grammars, whose languages consist of nonempty words), §3, p. 11 (finite sets of axioms of the forms $p, q \to r$ and $p / q \to r$ let such grammars generate arbitrary recursively enumerable languages, already in the right-division fragment, credited to the 1982 paper) and pp. 11–13 (binary grammars, Lemma 4, Theorem 3, and the replacement of the axioms with product).
