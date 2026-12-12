# EDT0L languages are effectively indexed languages

Every EDT0L language is an indexed language. Moreover, from the data that define an EDT0L language, an alphabet $C \supseteq A$, a finite set $H$ of endomorphisms of $C^*$, a nondeterministic finite automaton over $H$ and a start letter $\# \in C$, one can compute an indexed grammar for the language. This converts one description of a language into another; it does not decide inclusion between indexed languages, or any other property of a given indexed language.

## Depends on

- [EDT0L language](../word-equation-algorithms/solution-sets/edt0l-language.md)
- [Indexed grammars and indexed languages](indexed-grammars.md)

## Proof depends on

None.

## Expansion

Both sources state the inclusion without proving it. "Here, we do not need the exact definition of an EDT0L language, it suffices to know that the EDT0L languages are (effectively) a subclass of the indexed languages" (Ciobanu and Zetzsche, Section 4, after Theorem 20), and "EDT0L, which is a proper subclass of indexed languages" (Ciobanu, Diekert and Elder, abstract). A good expansion supplies a refereed source that proves the inclusion and the computability of the grammar, or a construction of an indexed grammar from the rational control and the endomorphisms.

## Sources

- Laura Ciobanu and Georg Zetzsche, "Slice closures of indexed languages and word equations with counting constraints", 39th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2024), 2024, <https://doi.org/10.1145/3661814.3662134>; read as the authors' preprint arXiv:2405.07911v1, Section 4 (after Theorem 20): the statement, not proved there.
- Laura Ciobanu, Volker Diekert and Murray Elder, "Solution sets for equations over free groups are EDT0L languages", Automata, Languages, and Programming (ICALP 2015), LNCS 9135, pp. 134–145, <https://doi.org/10.1007/978-3-662-47666-6_11>; read as arXiv:1502.03426v3, abstract: the inclusion of the EDT0L languages in the indexed languages, stated without proof.
