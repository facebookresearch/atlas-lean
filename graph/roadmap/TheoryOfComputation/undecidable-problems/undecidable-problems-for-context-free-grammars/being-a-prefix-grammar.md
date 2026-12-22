# Being a prefix grammar is undecidable

A [context-free grammar](../../automata-and-formal-languages/context-free-grammars-and-parsing/context-free-grammars/context-free-languages.md)
is a *prefix grammar* if the language generated from each nonterminal is prefix-free:
no word in that language is a proper prefix of another. In an encoded grammar the nonterminals
are the natural numbers. A nonterminal with no productions generates the empty language,
which is prefix-free.

No multi-stack Turing machine decides whether a given encoded context-free grammar over
$\{0,1\}$ is a prefix grammar.

## Sources

- Source: [Z. Ésik, *An undecidable property of context-free linear orders* (arXiv:1004.1736v1, Remark 2.1, crediting Boasson without specifying the alphabet or giving a proof)][esik2011undecidable] (not read; unverified). *Information Processing Letters* 111(3), 2011, pp. 107–109, doi:10.1016/j.ipl.2010.10.018.

[esik2011undecidable]: https://arxiv.org/abs/1004.1736v1
