# The symbol α takes no part in a rewrite step by a word equation of the theory of an instance

Let $T$ be the [theory of an instance](theory-of-a-word-problem-instance.md) of the word problem for monoids, with alphabet $G$, pairs $(u_1, v_1), \dots, (u_k, v_k)$ and words $u$, $v$, and let $E$ be its set of axioms, read as equations. Consider a [rewrite step](../equational-consequence-and-e-algebras.md) $s \leftrightarrow_E s'$ by one of the equations $u_i(x_1) = v_i(x_1)$, in either direction, at a position $p$ of $s$ with a substitution $\sigma$: $s|_p = u_i(\sigma(x_1))$ and $s' = s[v_i(\sigma(x_1))]_p$, or the same with $u_i$ and $v_i$ exchanged. Then the symbol $\alpha$ takes no part in the step: the symbols that the step removes and those that it inserts are letters of $G$, and every occurrence of $\alpha$ in $s|_p$ lies in $\sigma(x_1)$.

## Remarks

The source states: "Lemma 3.3. … 2. The symbol $\alpha$ does not take part in any rewrite step over $T$ concerning unary symbols." (p. 4). The page reads a rewrite step concerning unary symbols as a rewrite step by one of the equations (5), whose two sides consist of letters of $G$ and the variable $x_1$.

## Depends on

- [The equational theory of an instance of the word problem for monoids](theory-of-a-word-problem-instance.md)
- [Equational consequence and E-algebras](../equational-consequence-and-e-algebras.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk, S. Szawiel and M. Zawadowski, "Rigidity is undecidable", *Mathematical Structures in Computer Science* 24(6), 2014, article e240605, doi:10.1017/S096012951300087X; read as [arXiv:1204.4906v1](https://arxiv.org/abs/1204.4906v1), the authors' preprint of 22 April 2012, with its own page numbers, as the published version could not be read: Section 3, Lemma 3.3, item 2, p. 4.
