# Subsequence matching and analysis problems are undecidable for context-sensitive languages

For languages given by context-sensitive grammars, no algorithm decides whether some word, or every word, contains a given subsequence, nor whether some or all words are $k$-universal, nor whether the language has $m$-universal words for every $m$.

A word $w$ is a *subsequence* of $v$, written $w\le v$, if $w$ is obtained from $v$ by deleting letters. For an alphabet $\Sigma$ and $k\ge0$, a word is *$k$-universal* (with respect to $\Sigma$) if every word of $\Sigma^k$ is a subsequence of it. A grammar is *context-sensitive* if each production $p\to q$ has a left side $p$ that contains a nonterminal and satisfies $|p|\le|q|$, with no production $S\to\varepsilon$ (see [context-sensitive grammars](is-context-sensitive.md)); $L$ is the [language generated](language.md) by the given grammar.

**Theorem.** Each of the following problems is undecidable when the language $L$ is given by a context-sensitive grammar:
1. (*$\exists$-subsequence*) given $L$ and a word $w$, is there $v\in L$ with $w\le v$?
2. (*$\forall$-subsequence*) given $L$ and a word $w$, is $w\le v$ for every $v\in L$?
3. (*$\exists$-$k$-universality*) given $L$ and $k$, does $L$ contain a $k$-universal word?
4. (*$\forall$-$k$-universality*) given $L$ and $k$, is every word of $L$ $k$-universal?
5. (*$\infty$-universality*) given $L$, does $L$ contain an $m$-universal word for every $m\ge1$?

(Theorem 3 of the source, for Problems 1–5.) Here $k$-universality is taken with respect to the terminal alphabet $\Sigma$ of the given grammar, and, following the source, languages do not contain the empty word, which the definition above guarantees. For a nonempty terminal alphabet, as in the source ($\Sigma = \{1, \dots, \sigma\}$), adding $\varepsilon$ to $L$ would change the answer to Problem 1 for $w = \varepsilon$ and to Problem 3 for $k = 0$ when $L$ is otherwise empty, and would make Problem 2 false unless $w = \varepsilon$ and Problem 4 false unless $k = 0$; it would not change Problem 5. (Over an empty terminal alphabet $L$ is empty and $\varepsilon$ is $k$-universal for every $k$, so adding it would change Problem 3 for every $k$ and Problem 5, and leave Problem 4 true.)

By contrast, the source shows that all five problems are decidable for context-free languages given by grammars in Chomsky normal form, as they are for regular languages.

## Depends on

- [Context-sensitive grammars](is-context-sensitive.md)
- [Language of an unrestricted grammar](language.md)
- [Chomsky normal form](../../context-free-grammars-and-parsing/chomsky-normal-form/is-chomsky-normal-form.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Emptiness of a linear bounded automaton on computable input slices is undecidable](../../../undecidable-problems/emptiness-problem-for-linear-bounded-automata/exists-is-lba-not-computable-pred-forall.md)
- [Context-sensitive grammars for halting on fenced input slices](../../../undecidable-problems/emptiness-problem-for-linear-bounded-automata/context-sensitive-grammars-for-fenced-slices.md)
- [Equivalence of multi-stack decidability and computability](../../../computability/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md)

## Sources

- Szilárd Zsolt Fazekas, Tore Koß, Horst Patrick Kretschmer, Florin Manea, Robert Mercaş and Timo Specht, "Subsequence Matching and Analysis Problems for Formal Languages", *RAIRO - Theoretical Informatics and Applications* 60 (2026), article 36, doi:[10.1051/ita/2026036](https://doi.org/10.1051/ita/2026036); read in arXiv:2410.07992v1 ([arXiv](https://arxiv.org/abs/2410.07992v1)), whose numbering is used: Problems 1–5 (introduction), the definitions of Section 2 (subsequences, $k$-universality, context-sensitive grammars), Theorem 3 (Section 3) and its proof, and the decidability results for context-free languages in Sections 4–6.
