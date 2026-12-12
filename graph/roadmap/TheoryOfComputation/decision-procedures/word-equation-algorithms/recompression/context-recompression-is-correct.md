# Correctness of the recompression algorithm for context equations

The recompression algorithm for context equations never answers YES on an unsolvable equation, and answers YES on a solvable one after a logarithmic number of phases, for suitable guesses, within polynomial storage.

Let $\Sigma$ be a finite ranked signature with maximal arity $k \ge 1$ and a letter of each arity $0, \dots, k$, and let $u = v$ be a [context equation](equation.md) over $\Sigma$ of size $n$. Run the [recompression algorithm](context-equation-recompression.md) on it.

1. If $u = v$ has no [solution](is-solution.md), no sequence of guesses makes the algorithm answer YES.
2. If $u = v$ has a solution, let $N$ be the size of a [size-minimal solution](is-size-minimal.md). For appropriate guesses, the algorithm answers YES after $O(\log N)$ phases, while storing equations of $O(nk)$ symbols and using $O(n^2 k^2)$ bits of memory in addition.

## Depends on

- [Context equations](equation.md)
- [Solutions of a context equation](is-solution.md)
- [Size-minimal solutions](is-size-minimal.md)
- [Recompression algorithm for context equations](context-equation-recompression.md)

## Proof depends on

- [Invariants of the recompression algorithm for context equations](context-recompression-invariants.md)

## Sources

- Artur Jeż, "Context Unification is in PSPACE", ICALP 2014, LNCS 8573, 244–255 (2014), https://doi.org/10.1007/978-3-662-43951-7_21; read as arXiv:1310.4367v2, https://arxiv.org/abs/1310.4367v2, Theorem 2 (Section 6), which it states with "returns NO" for an unsolvable input and "in $O(\log N)$ phases it returns YES" for a solvable one, and Lemma 15 (Section 6.1), from which the soundness and the storage bounds follow
