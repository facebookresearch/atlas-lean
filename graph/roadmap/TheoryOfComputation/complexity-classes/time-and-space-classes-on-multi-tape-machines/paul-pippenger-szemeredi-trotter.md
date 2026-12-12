# Paul–Pippenger–Szemerédi–Trotter theorem: DTIME(n) is strictly contained in NTIME(n)

For multi-tape Turing machines, linear-time nondeterminism is strictly more powerful than linear-time determinism.

**Theorem (Paul, Pippenger, Szemerédi, and Trotter, 1983).** Over the standard multi-tape Turing machine model with a fixed finite number of tapes and tape alphabet,

$$
\mathsf{DTIME}(n) \subsetneq \mathsf{NTIME}(n).
$$

Equivalently, there exists a language decided in $O(n)$ steps by a nondeterministic multi-tape Turing machine that cannot be decided in $O(n)$ steps by any deterministic multi-tape Turing machine.

## Depends on

- [Deterministic time classes on multi-tape machines](dtime.md)

## Proof depends on

- [Hopcroft–Paul–Valiant pebbling bound: bounded in-degree DAGs on N vertices need only O(N/log N) pebbles](../catalytic-space-and-tree-evaluation/space-efficient-circuit-and-tree-evaluation/hopcroft-paul-valiant-pebbling-bound.md)
- [Hopcroft–Paul–Valiant: multitape time t is simulable in space O(t / log t)](../catalytic-space-and-tree-evaluation/space-efficient-circuit-and-tree-evaluation/hopcroft-paul-valiant-time-in-space.md)

## Expansion

Formalize multi-tape nondeterministic time classes $\mathsf{NTIME}(t)$ and bounded-alternation classes $\Sigma_k\text{-}\mathsf{TIME}(t)$. Establish: (1) the block-respecting multi-tape Turing machine simulation of Hopcroft–Paul–Valiant; (2) the deterministic-to-$\Sigma_4$-alternating speedup simulation $\mathsf{DTIME}(t) \subseteq \Sigma_4\text{-}\mathsf{TIME}(t / \log^* t)$ using the graph-pebbling / superconcentrator decomposition of bounded in-degree DAGs (Paul–Pippenger–Szemerédi–Trotter); and (3) a diagonalization / indirect hierarchy argument showing that $\mathsf{DTIME}(n) = \mathsf{NTIME}(n)$ would collapse $\Sigma_4\text{-}\mathsf{TIME}(n / \log^* n)$ into $\mathsf{DTIME}(n)$, contradicting the nondeterministic time hierarchy theorem (Seiferas–Fischer–Meyer / Žák).

## Sources

- W. J. Paul, N. Pippenger, E. Szemerédi, and W. T. Trotter, "On determinism versus non-determinism and related problems", *Proceedings of the 24th Annual IEEE Symposium on Foundations of Computer Science (FOCS 1983)*, 429–438.
