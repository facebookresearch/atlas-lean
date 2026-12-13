# Paul–Pippenger–Szemerédi–Trotter theorem: $\mathsf{DTIME}(n) \subsetneq \mathsf{NTIME}(n)$

For multi-tape Turing machines, linear-time nondeterminism is strictly more powerful than linear-time determinism.

**Theorem (Paul, Pippenger, Szemerédi, and Trotter, 1983).** Over standard multi-tape Turing machines (each with finitely many tapes and a finite tape alphabet),

$$
\mathsf{DTIME}(n) \subsetneq \mathsf{NTIME}(n).
$$

Equivalently, there exists a language decided in $O(n)$ steps by a nondeterministic multi-tape Turing machine that is not decided in $O(n)$ steps by any deterministic multi-tape Turing machine.

## Depends on

- [Deterministic time classes on multi-tape machines](../complexity-classes/time-and-space-classes-on-multi-tape-machines/dtime.md)
- [Nondeterministic time classes](../complexity-classes/time-and-space-complexity-classes/ntime.md)

## Proof depends on

The segregator / DAG-decomposition lemma for bounded in-degree graphs, the block-respecting multi-tape simulation, the alternating speedup $\mathsf{DTIME}(t) \subseteq \Sigma_4\text{-}\mathsf{TIME}(t / \log^* t)$, and the tight nondeterministic time hierarchy theorem are proof prerequisites still to be supplied, as listed below.

## Expansion

Add planned proof-prerequisite pages for the block-respecting multi-tape Turing machine simulation, the Paul–Pippenger–Szemerédi–Trotter alternating speedup $\mathsf{DTIME}(t) \subseteq \Sigma_4\text{-}\mathsf{TIME}(t / \log^* t)$ (via DAG decomposition of bounded in-degree computation graphs), and the tight nondeterministic time hierarchy theorem (Seiferas–Fischer–Meyer 1978 / Žák 1983, separating $\mathsf{NTIME}(n)$ from $\mathsf{NTIME}(n \log^* n)$). Deduce $\mathsf{DTIME}(n) \subsetneq \mathsf{NTIME}(n)$ by an indirect argument: if $\mathsf{DTIME}(n) = \mathsf{NTIME}(n)$, then padding collapses $\Sigma_4\text{-}\mathsf{TIME}(n)$ into $\mathsf{DTIME}(n)$, giving $\mathsf{NTIME}(n \log^* n) \subseteq \mathsf{DTIME}(n \log^* n) \subseteq \Sigma_4\text{-}\mathsf{TIME}(n) \subseteq \mathsf{NTIME}(n)$, contradicting the tight nondeterministic time hierarchy theorem.

## Sources

- W. J. Paul, N. Pippenger, E. Szemerédi, and W. T. Trotter, "On determinism versus non-determinism and related problems", *Proceedings of the 24th Annual IEEE Symposium on Foundations of Computer Science (FOCS 1983)*, 429–438.
