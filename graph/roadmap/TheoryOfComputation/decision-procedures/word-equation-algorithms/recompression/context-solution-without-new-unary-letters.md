# Solutions need no unary letter outside the equation

A solution of a context equation can be shrunk, by deleting the unary letters absent from the equation, to a solution that is no larger and uses no unary letter outside the equation.

Let $\Sigma$ be a finite ranked signature and $u = v$ a [context equation](equation.md) over $\Sigma$. For every [solution](is-solution.md) $S$ of $u = v$ there is a solution $S'$ of $u = v$ with $|S'(u)| \le |S(u)|$, counted in [nodes](term-size.md), such that every unary letter occurring in $S'(u)$ occurs in $u$ or $v$. The solution $S'$ arises from $S$ by deleting, in every value $S(x)$ and $S(X)$, each node labelled by a unary letter that occurs in neither $u$ nor $v$, a node being replaced by its only child.

## Depends on

- [Context equations](equation.md)
- [Solutions of a context equation](is-solution.md)
- [Size of a ground term](term-size.md)

## Proof depends on

None.

## Sources

- Artur Jeż, "Context Unification is in PSPACE", ICALP 2014, LNCS 8573, 244–255 (2014), https://doi.org/10.1007/978-3-662-43951-7_21; read as arXiv:1310.4367v2, https://arxiv.org/abs/1310.4367v2, Lemma 7, second claim ("for each solution $S$ there exists a solution $S'$ that uses only unary letters that are present in $u = v$ and $|S'(u)| \le |S(u)|$") and its proof (Section 3.2)
