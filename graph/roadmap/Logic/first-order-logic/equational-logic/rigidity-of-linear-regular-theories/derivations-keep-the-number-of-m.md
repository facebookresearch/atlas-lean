# Derivations in the theory of an instance keep the number of occurrences of m

Let $T$ be the [theory of an instance](theory-of-a-word-problem-instance.md) of the word problem for monoids, with alphabet $G$, pairs $(u_1, v_1), \dots, (u_k, v_k)$ and words $u$, $v$, and let $E$ be its set of axioms, read as equations. Every [rewrite step](../equational-consequence-and-e-algebras.md) $s \leftrightarrow_E s'$ of $T$ is of one of two kinds:

- a step by one of the equations $u_i(x_1) = v_i(x_1)$, in either direction, which replaces a subterm $u_i(t)$ of $s$ by $v_i(t)$ or a subterm $v_i(t)$ by $u_i(t)$, and so removes and inserts only letters of $G$;
- a step by the equation $m(u(\alpha(x_1)), x_2) = m(v(\alpha(x_2)), x_1)$, in either direction, at a position of $s$ whose subterm has the root symbol $m$.

In particular, if $s \leftrightarrow_E^* s'$, then $s$ and $s'$ have the same number of occurrences of the symbol $m$.

## Remarks

The source states: "Lemma 3.3. … 3. Each rewrite step over $T$ concerns only unary symbols or it is performed on a subterm with the root labeled $m$. In particular, no derivation changes the number of symbols $m$." and "Remark. Last property says that in the derivations in $T$ we can trace the identity of each symbol $m$. We are going to use it when arguing about derivations." (p. 4).

## Depends on

- [The equational theory of an instance of the word problem for monoids](theory-of-a-word-problem-instance.md)
- [Equational consequence and E-algebras](../equational-consequence-and-e-algebras.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk, S. Szawiel and M. Zawadowski, "Rigidity is undecidable", *Mathematical Structures in Computer Science* 24(6), 2014, article e240605, doi:10.1017/S096012951300087X; read as [arXiv:1204.4906v1](https://arxiv.org/abs/1204.4906v1), the authors' preprint of 22 April 2012, with its own page numbers, as the published version could not be read: Section 3, Lemma 3.3, item 3, and the remark after it, p. 4.
