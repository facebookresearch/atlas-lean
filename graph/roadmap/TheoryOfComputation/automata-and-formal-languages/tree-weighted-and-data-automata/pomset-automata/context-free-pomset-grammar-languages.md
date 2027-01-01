# Languages of context-free pomset grammars

Take an alphabet $\Sigma$, a finite set $N$ of nonterminals with a specified start
symbol $S\in N$, and a finite set of productions $X\to t$. Here $X\in N$ and $t$ is a
finite term built from the empty symbol, letters, nonterminals, and the two binary
constructors for [sequential and parallel product](series-parallel-pomsets.md). The finite
nonterminal set is nonempty because it contains $S$; the alphabet need not be finite.

Derivation is inductive. The empty symbol derives the empty [pomset](pomsets.md), and a
letter derives its one-event pomset. A nonterminal derives a pomset if some right-hand side
of one of its productions derives it. For a product term, derive a pomset from each factor
and compose the two in the order and with the product named by that constructor.
The grammar's language is the set of pomsets derivable from the term consisting of $S$.
Only finite derivations count, and a production need not be unique for its nonterminal.

## Related topics

- [A grammar derivation yields a series-parallel pomset](series-parallel-2.md)
- Wanted correspondence over a finite alphabet: [finite automaton to grammar](exists-grammar-of-finite-pa.md) and [grammar to finite automaton](exists-finite-pa-of-grammar.md).

## Sources

- T. Kappé, P. Brunet, B. Luttik, A. Silva and F. Zanasi, [On series-parallel pomset languages: rationality, context-freeness and automata](https://arxiv.org/abs/1812.03058v2), *J. Log. Algebr. Methods Program.* 103 (2019), 130–153, version 2, §6, paragraph defining context-free pomset grammars before Theorem 6.1.
