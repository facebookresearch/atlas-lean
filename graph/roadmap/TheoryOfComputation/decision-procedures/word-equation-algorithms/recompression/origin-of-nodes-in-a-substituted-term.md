# Origin of the nodes of a substituted term

Each node of the value of a term under a substitution comes either from a letter of the term or from the value of exactly one occurrence of a variable.

Let $\Sigma$ be a ranked signature, $\mathcal{V}$ a set of first-order variables and $\mathcal{C}$ a set of context variables, let $S$ be a [substitution](subst.md) and $u$ a [term](term.md) over $\Sigma \cup \mathcal{V} \cup \mathcal{C}$. The nodes of $S(u)$, as defined by [applying a substitution](apply-subst.md), get an origin by recursion on $u$, following the clauses $S(f(t_1, \dots, t_m)) = f(S(t_1), \dots, S(t_m))$, $S(x)$ and $S(X\,t) = S(X)\, S(t)$:

- in $S(f(t_1, \dots, t_m))$ the root comes from this occurrence of the letter $f$, which is an explicit letter, and each other node has the origin it has in $S(t_i)$;
- all nodes of $S(x)$ come from this occurrence of the first-order variable $x$;
- in $S(X\,t) = S(X)\, S(t)$ the nodes of $S(X)$, the hole $\Omega$ excepted, come from this occurrence of the context variable $X$, and the nodes of $S(t)$ have the origin they have in $S(t)$.

For an equation $u = v$, the nodes of $S(u)$ and of $S(v)$ are treated in the same way. Two nodes come from the same occurrence when their origin is the same occurrence of a variable. A substitution $S$ is called nonempty for the equation when $S(X) \neq \Omega$ for each context variable $X$ that occurs in it; this is the substitution form of a [nonempty solution](is-nonempty.md), which also requires $S$ to solve the equation.

## Depends on

- [Terms](term.md)
- [Substitutions](subst.md)
- [Applying a substitution](apply-subst.md)
- [Nonempty solutions](is-nonempty.md)

## Proof depends on

None.

## Sources

- Artur Jeż, "Context Unification is in PSPACE", ICALP 2014, LNCS 8573, 244–255 (2014), https://doi.org/10.1007/978-3-662-43951-7_21; read as arXiv:1310.4367v2, https://arxiv.org/abs/1310.4367v2, Definition 3 and the paragraph after it on the occurrences that "come from $u$" or "come from $X$ (or $x$)" (Section 3.1); the identification of the occurrence follows the source's own characterisation of crossing occurrences in Section 4.2, by which two adjacent nodes from two different occurrences, as in $X\,Y$, are crossing
