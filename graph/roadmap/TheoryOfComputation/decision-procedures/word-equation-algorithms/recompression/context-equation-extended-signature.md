# Solutions over an extended signature give solutions over the signature

If a context equation has a solution over a signature extended by letters of at most the maximal arity, it has a solution over the original signature.

Let $\Sigma$ be a ranked signature that contains a constant and a letter of its maximal arity $k$, and let $\Sigma' \supseteq \Sigma$ be a ranked signature in which every letter of $\Sigma' \setminus \Sigma$ has arity at most $k$. Let $u = v$ be a [context equation](equation.md) over $\Sigma$. If $u = v$ has a [solution](is-solution.md) with values over $\Sigma'$, then it has a solution with values over $\Sigma$.

## Depends on

- [Context equations](equation.md)
- [Solutions of a context equation](is-solution.md)

## Proof depends on

None.

## Sources

- Artur Jeż, "Context Unification is in PSPACE", ICALP 2014, LNCS 8573, 244–255 (2014), https://doi.org/10.1007/978-3-662-43951-7_21; read as arXiv:1310.4367v2, https://arxiv.org/abs/1310.4367v2, Lemma 4 (Section 3.1) and its proof, which replaces each letter $h(t_1, \dots, t_m)$ of $\Sigma' \setminus \Sigma$ by $f(t_1, \dots, t_m, a, \dots, a)$ for a letter $f$ of arity $k$ and a constant $a$ of $\Sigma$; the source's size bound on the new solution is not stated here
