# Substituting a nonterminal in a production keeps the language

Let $g$ be an [encoded context-free grammar](../encodings-of-context-free-grammars/encoded-cfg.md) over a type of terminals $T$, and let $X$, $\alpha_1$, $B$, $\alpha_2$ be a nonterminal $X$, words $\alpha_1,\alpha_2$ over nonterminals and terminals and a nonterminal $B$ such that $p=(X,\ \alpha_1B\alpha_2)$ is one of its productions; the split of the right-hand side is part of the data, as $B$ may occur several times, and let $\beta_1,\ldots,\beta_s$ be the right-hand sides of all productions of $g$ with left-hand side $B$, $p$ itself included if $X=B$. Let $g_p$ be the encoded grammar with the same start whose productions are those of $g$ other than $p$, together with $X\to\alpha_1\beta_j\alpha_2$ for $j=1,\ldots,s$. Then $g_p$ generates the same language as $g$, and $(g,X,\alpha_1,B,\alpha_2)\mapsto g_p$ is primitive recursive when $T$ has decidable equality and a primitive recursive encoding.

## Depends on

- [Encoded context-free grammars](../encodings-of-context-free-grammars/encoded-cfg.md)

## Proof depends on

None.

Empty productions are allowed; a nonterminal node of a derivation tree that uses one has no children and contributes the empty word.

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- J. E. Hopcroft and J. D. Ullman, *Introduction to Automata Theory, Languages, and Computation*, Addison-Wesley, 1979, §4.6, for the substitution of productions, as background.
- The statement in this form and its proof are derived here.
