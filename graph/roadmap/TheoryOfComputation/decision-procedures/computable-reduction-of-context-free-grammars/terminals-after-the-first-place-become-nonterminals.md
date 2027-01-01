# Moving terminals after the first place of a right-hand side to new nonterminals

Let $T$ be a type of terminals with decidable equality and a primitive recursive encoding, and let $g$ be an [encoded context-free grammar](../encodings-of-context-free-grammars/encoded-cfg.md) over $T$ in which no right-hand side is empty and none is a single nonterminal, as for the [reduced grammar](reduce.md). Let $k$ be one more than the largest entry of the [list of nonterminals of $g$](nt-list.md), which contains its start, every left-hand side and every nonterminal of a right-hand side (and $k=0$ cannot occur, as the list contains the start), and let $a_0,\ldots,a_{r-1}$ be the distinct terminals that occur in its right-hand sides, in the order of their first occurrence. Let $g^\flat$ be the encoded grammar with the start of $g$ whose productions are

- for each production of $g$, the production with the same left-hand side whose right-hand side keeps its first symbol and replaces every later occurrence of a terminal $a_i$ by the nonterminal $k+i$;
- for each $i<r$, the production $k+i\to a_i$.

Then every right-hand side of $g^\flat$ is either a terminal followed by nonterminals only, or a list of at least two nonterminals; $g^\flat$ generates the same language as $g$; and $g\mapsto g^\flat$ is primitive recursive on the grammars with this property.

## Depends on

- [Encoded context-free grammars](../encodings-of-context-free-grammars/encoded-cfg.md)
- [Nonterminals of an encoded grammar](nt-list.md), for $k$

## Proof depends on

None.

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- J. E. Hopcroft and J. D. Ullman, *Introduction to Automata Theory, Languages, and Computation*, Addison-Wesley, 1979, §4.6, for the construction, as background.
- The statement in this form and its proof are derived here.
