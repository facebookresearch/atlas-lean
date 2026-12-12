# Recompression accepts a solvable context equation in logarithmically many phases

For suitable guesses, the recompression algorithm for context equations answers YES on a solvable equation after a logarithmic number of phases, within polynomial storage.

Let $\Sigma$ be a finite ranked signature with maximal arity $k \ge 1$ and a letter of each arity $0, \dots, k$, and let $u = v$ be a [context equation](equation.md) over $\Sigma$ of size $n$ that has a [solution](is-solution.md). Let $N$ be the size of a [size-minimal solution](is-size-minimal.md). Then for appropriate guesses, the [recompression algorithm](context-equation-recompression.md) answers YES on $u = v$ after $O(\log N)$ phases, while storing equations of $O(nk)$ symbols and, for guesses that follow solutions as in item 4 of the invariants, using $O(n^2 k^2)$ bits of memory in addition. That no run answers YES when $u = v$ has no solution is the soundness stated with the [invariants of the algorithm](context-recompression-invariants.md).

## Depends on

- [Context equations](equation.md)
- [Solutions of a context equation](is-solution.md)
- [Size-minimal solutions](is-size-minimal.md)
- [Recompression algorithm for context equations](context-equation-recompression.md)

## Proof depends on

- [Invariants of the recompression algorithm for context equations](context-recompression-invariants.md)

## Sources

- Artur Jeż, "Context Unification is in PSPACE", ICALP 2014, LNCS 8573, 244–255 (2014), https://doi.org/10.1007/978-3-662-43951-7_21; read as arXiv:1310.4367v2, https://arxiv.org/abs/1310.4367v2, Theorem 2 (Section 6), which it states with "if the input equation is satisfiable then for some nondeterministic choices in $O(\log N)$ phases it returns YES", and Lemma 15 (Section 6.1), from which the storage bounds follow; the algorithm's first step removes the context variables that have the empty value in a solution, by the remark after Definition 3 (Section 3.1), so that the first phase starts with a nonempty solution; the source also states "if the input equation is not-satisfiable then it returns NO", which the page replaces by the soundness of Lemma 15, as a run may fail to halt
