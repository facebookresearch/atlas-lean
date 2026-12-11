# The bracketed grammar with empty filler trees

Let $G=(V,\Sigma,P,S)$ be a context-free grammar with nonterminal set $V$, terminal alphabet $\Sigma$, productions $P$, and start symbol $S$. Suppose every production is either $N\to t$, for $t\in\Sigma$, or $N\to AB$, for $A,B\in V$. Take two fresh terminal symbols, written $\langle$ and $\rangle$. The associated binary flattened tree grammar $G'$ has terminal alphabet $\Sigma'=\Sigma\cup\{\langle,\rangle\}$, a distinct nonterminal $X'$ for each $X\in V$, one further nonterminal $E'$, and start symbol $S'$. Its productions are exactly these:

- For each $N\to t$ in $P$, include $N'\to t$.
- For each $N\to AB$ in $P$, include $N'\to\langle A'B'\rangle$.
- For every $X\in V$, include both $X'\to\langle E'X'\rangle$ and $X'\to\langle X'E'\rangle$.
- Include $E'\to\langle\,\rangle$ and $E'\to\langle E'E'\rangle$.

Thus $E'$ generates the bracket words of binary trees with empty leaves. The two rules for $X'$ allow such a tree to be inserted on either side of a subtree without printing a new letter of $\Sigma$.

## Depends on

- [Context-free grammars and their generated languages](../../grammars-and-pushdown-automata/context-free-languages.md)
- [Chomsky normal form](../../grammars-and-pushdown-automata/chomsky-normal-form/is-chomsky-normal-form.md)
- [Binary flattened tree grammars](../binary-flattened-tree-grammars-and-regular-separ.md)

## Proof depends on

None.

## Sources

- E. Kopczyński, “Invisible Pushdown Languages”, *LICS 2016*, pp. 867–872, [doi:10.1145/2933575.2933579](https://doi.org/10.1145/2933575.2933579); [arXiv:1511.00289v1](https://arxiv.org/abs/1511.00289v1), §2 (binary flattened tree grammars) and §3, productions (1)–(6) and the paragraph following them.
