# Pattern languages with regular constraints

A pattern is a word over letters and variables; its erasing language collects the words obtained by substituting arbitrary words, possibly empty, for the variables, and with regular constraints each variable may only be replaced by words of a given regular language. The notions are defined on their own pages, over an arbitrary type of letters (the source's alphabet is finite and nonempty) and with variables numbered by natural numbers:

- a [pattern](pattern.md), a nonempty word over letters and variables;
- [applying a substitution](subst-word.md) to a pattern word, keeping letters and replacing each variable by its image;
- the [erasing pattern language](erasing-language.md) $L_E(p)$ and the [non-erasing pattern language](non-erasing-language.md) $L_{NE}(p)$, the latter requiring every variable of $p$ to receive a nonempty word;
- a [pattern with regular constraints](constrained-pattern.md), each constraint given by a finite automaton, and the [constraint language](constraint-lang.md) of a variable, all words when the variable is unconstrained;
- the [erasing](erasing-constrained-language.md) and [non-erasing](non-erasing-constrained-language.md) pattern languages with regular constraints, $L_E(p, r_p)$ and $L_{NE}(p, r_p)$, over $r_p$-valid substitutions;
- a [terminal-free pattern with regular constraints](terminal-free-constrained-pattern.md), whose word contains no letters.

[Inclusion of pattern languages is undecidable](pattern-language-inclusion-undecidable.md) for every finite alphabet with at least two letters, for erasing and non-erasing languages alike, and so is inclusion with regular constraints, in general and for terminal-free patterns.

## Sources

- D. Nowotka and M. Wiedenhöft, "The equivalence problem of E-pattern languages with regular constraints is undecidable", *Theoretical Computer Science* 1083, article 116126, 2026, doi:10.1016/j.tcs.2026.116126; conference version in *Implementation and Application of Automata (CIAA 2024)*, Lecture Notes in Computer Science, pp. 276–288, Springer, 2024, doi:10.1007/978-3-031-71112-1_20. Read in arXiv:2411.07275v1: Section 2 (patterns, substitutions, erasing and non-erasing pattern languages, regular constraints) and the known results of Section 2.2 (Theorem 2 on inclusion and Corollary 3 for regular constraints), with the numbering of that version.
