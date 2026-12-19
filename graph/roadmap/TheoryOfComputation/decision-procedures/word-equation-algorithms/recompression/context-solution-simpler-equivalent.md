# Solutions with at most one new letter of each arity

Every solution of a context equation can be turned, by renaming letters within their arities, into a solution in which, for each arity, at most one letter occurs that is absent from the equation.

Let $\Sigma$ be a finite ranked signature with maximal arity $k$, and let $u = v$ be a [context equation](equation.md) over $\Sigma$. The letters of $u = v$ are the letters of $\Sigma$ that occur in $u$ or $v$. For a map $h \colon \Sigma \to \Sigma$ that keeps the arity of every letter and a [substitution](subst.md) $S$, let $h \circ S$ be the substitution that replaces each letter $a$ in each value $S(x)$ and $S(X)$ by $h(a)$ and leaves the hole $\Omega$ alone. A substitution obtained this way is a simpler equivalent of $S$.

For every [solution](is-solution.md) $S$ of $u = v$ there is an arity-preserving map $h \colon \Sigma \to \Sigma$ that fixes every letter of $u = v$ such that $h \circ S$ is a solution of $u = v$ and, for each $k' = 0, 1, \dots, k$, at most one letter of arity $k'$ occurs in $(h \circ S)(u)$ without being a letter of $u = v$.

## Depends on

- [Context equations](equation.md)
- [Substitutions](subst.md)
- [Solutions of a context equation](is-solution.md)

## Proof depends on

None.

## Sources

- Artur Jeż, "Context Unification is in PSPACE", ICALP 2014, LNCS 8573, 244–255 (2014), https://doi.org/10.1007/978-3-662-43951-7_21; read as arXiv:1310.4367v2, https://arxiv.org/abs/1310.4367v2, Lemma 7, first claim (Section 3.2); the map fixing the letters of the equation is the one its proof defines, which replaces the letters of one arity that occur in $S(u)$ outside $u = v$ by a single one of them
