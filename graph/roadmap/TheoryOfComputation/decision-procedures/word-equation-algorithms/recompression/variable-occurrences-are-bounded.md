# The recompression algorithm keeps few first-order variables

During any run of the recompression algorithm on a context equation of size $n$, each context variable owns at most $k - 1$ first-order variables, so the stored equation has at most $kn$ occurrences of first-order variables.

Let $u = v$ be a [context equation](equation.md) of size $n$ over a signature with maximal arity $k \ge 1$, and consider a run of the [recompression algorithm](context-equation-recompression.md) on it, with arbitrary guesses. When $\mathrm{GenPop}$ replaces a context variable $X$ by $X\, f(x_1, \dots, x_{i-1}, \Omega, x_{i+1}, \dots, x_m)$, each new variable $x_j$ occurring in the replacement of an occurrence of $X$ is owned by that occurrence of $X$ as long as it stays in the equation; the first-order variables that an occurrence of $X$ owns, over all such replacements, are the variables it owns. When $X$ is removed, the variables its occurrences own are disowned; a first-order variable replaced by a constant leaves the equation. Then, at every moment of the run:

1. every context variable in the stored equation owns at most $k - 1$ first-order variables, whatever the guesses;
2. the stored equation has at most $n$ occurrences of context variables and at most $kn$ occurrences of first-order variables.

## Depends on

- [Context equations](equation.md)
- [Recompression algorithm for context equations](context-equation-recompression.md)

## Proof depends on

None.

## Sources

- Artur Jeż, "Context Unification is in PSPACE", ICALP 2014, LNCS 8573, 244–255 (2014), https://doi.org/10.1007/978-3-662-43951-7_21; read as arXiv:1310.4367v2, https://arxiv.org/abs/1310.4367v2, Lemma 17 and its proof (Section 6.1.2), which defines ownership and shows that a context variable that pops a letter down in $\mathrm{GenPop}$ owns no variable before, using the domination of owned occurrences by their owner; no context variable is introduced during a run, which gives the bound on their occurrences
