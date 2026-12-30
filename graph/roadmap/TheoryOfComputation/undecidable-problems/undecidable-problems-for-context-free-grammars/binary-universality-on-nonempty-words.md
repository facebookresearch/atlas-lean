# Whether a binary grammar generates every nonempty word is undecidable

No multi-stack machine decides, for an
[encoded context-free grammar](../../decision-procedures/encodings-of-context-free-grammars/encoded-cfg.md) $G$ over the alphabet $\{0, 1\}$,
whether every nonempty word over $\{0, 1\}$ belongs to the language of $G$.

The empty word is left out because grammars without empty productions do not generate it.

## Depends on

- [Encoded context-free grammars](../../decision-procedures/encodings-of-context-free-grammars/encoded-cfg.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Whether a context-free grammar generates every word is undecidable](exists-not-tm2-decidable-univ.md), for a grammar over some finite
  alphabet $T$, which is not empty
- [Multi-stack decidable predicates are exactly the computable predicates](../../computability/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md),
  for undecidability along a computable reduction
- [Membership for context-free grammars is decidable](../../decision-procedures/emptiness-of-context-free-grammars/tm2-decidable-mem-language.md),
  for the grammars that do not generate the empty word, which are sent to a fixed grammar with empty language
- [Coding the terminals of an encoded grammar](../../automata-and-formal-languages/context-free-grammars-and-parsing/terminal-word-coding-of-encoded-context-free-gra/map-terminals.md),
  [The language of a coded grammar](../../automata-and-formal-languages/context-free-grammars-and-parsing/terminal-word-coding-of-encoded-context-free-gra/language-map-terminals.md)
  and [Coding grammars is primitive recursive](../../automata-and-formal-languages/context-free-grammars-and-parsing/terminal-word-coding-of-encoded-context-free-gra/primrec-map-terminals.md),
  for the code of $T$ by distinct binary blocks of one length $m \ge 1$
- [Regular languages over a finite alphabet are context-free](../../automata-and-formal-languages/context-free-grammars-and-parsing/context-free-grammars/is-context-free.md)
  and [A language is context-free exactly when an encoded grammar generates it](../../decision-procedures/encodings-of-context-free-grammars/is-context-free-iff.md),
  for a fixed encoded grammar of the nonempty binary words that are not concatenations of code blocks; its productions are added to those of the
  coded grammar with a new start nonterminal

## Expansion

A good expansion gives a page to the encoded grammar whose language is the union of the coded language and the regular language of the
nonempty binary words that are not concatenations of code blocks, and a page to the reduction, computable on encoded grammars.

## Sources

The main result is derived here from the linked page on [universality over a finite
alphabet](exists-not-tm2-decidable-univ.md), which names its source.
