# EDT0L languages are effectively indexed languages

Every EDT0L language is an indexed language. Moreover, from a nondeterministic finite automaton over endomorphisms that defines an EDT0L language one can compute an indexed grammar for it. This converts one description of a language into another; it does not decide inclusion between indexed languages, or any other property of a given indexed language.

## Depends on

- [EDT0L languages](edt0l-languages.md)
- [Indexed grammars and indexed languages](indexed-grammars.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. The source states the effective inclusion without proof: "it suffices to know that the EDT0L languages are (effectively) a subclass of the indexed languages". That the inclusion is proper is stated in the abstract of Ciobanu, Diekert and Elder.

## Sources

- Laura Ciobanu and Georg Zetzsche, "Slice closures of indexed languages and word equations with counting constraints", 39th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2024), 2024, <https://doi.org/10.1145/3661814.3662134>; read as the authors' preprint arXiv:2405.07911v1, Section 4 (the paragraph after Theorem 20: "Here, we do not need the exact definition of an EDT0L language, it suffices to know that the EDT0L languages are (effectively) a subclass of the indexed languages"); the statement is not proved there.
- Laura Ciobanu, Volker Diekert and Murray Elder, "Solution sets for equations over free groups are EDT0L languages", Automata, Languages, and Programming (ICALP 2015), LNCS 9135, pp. 134–145, <https://doi.org/10.1007/978-3-662-47666-6_11>; arXiv:1502.03426v3, abstract (EDT0L "is a proper subclass of indexed languages").
