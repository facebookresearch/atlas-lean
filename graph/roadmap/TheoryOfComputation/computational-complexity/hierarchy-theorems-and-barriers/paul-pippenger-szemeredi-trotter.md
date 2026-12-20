# Paul–Pippenger–Szemerédi–Trotter theorem: $\mathsf{DTIME}(n) \subsetneq \mathsf{NTIME}(n)$

For multi-tape Turing machines, linear-time nondeterminism is strictly more powerful than linear-time determinism.

**Theorem (Paul, Pippenger, Szemerédi, and Trotter, 1983).** Over standard multi-tape Turing machines (each with finitely many tapes and a finite tape alphabet),

$$
\mathsf{DTIME}(n) \subsetneq \mathsf{NTIME}(n).
$$

Equivalently, there exists a language decided in $O(n)$ steps by a nondeterministic multi-tape Turing machine that is not decided in $O(n)$ steps by any deterministic multi-tape Turing machine.

## Depends on

- [Deterministic time classes on multi-tape machines](../../complexity-classes/machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/dtime.md)
- [Nondeterministic time classes](../../complexity-classes/time-and-space-complexity-classes/ntime.md)

## Proof depends on

None (the segregator / DAG-decomposition lemma, block-respecting multi-tape simulation, alternating speedup for $t(n) \ge n \log^* n$, and tight nondeterministic time hierarchy prerequisites are outlined below).

## Expansion

Add planned proof-prerequisite pages for the block-respecting multi-tape Turing machine simulation, the Paul–Pippenger–Szemerédi–Trotter alternating speedup $\mathsf{DTIME}(t(n)) \subseteq \Sigma_4\text{-}\mathsf{TIME}(t(n) / \log^* t(n))$ for time-constructible $t(n) \ge n \log^* n$ (via DAG decomposition of bounded in-degree computation graphs; PPST, 1983, Theorem 3.3 and Section 4), and the tight nondeterministic time hierarchy theorem invoked in PPST (1983, Section 4) (Seiferas, Fischer, and Meyer, 1978, and Žák, 1983, separating $\mathsf{NTIME}(n)$ from $\mathsf{NTIME}(n \log^* n)$). Deduce $\mathsf{DTIME}(n) \subsetneq \mathsf{NTIME}(n)$ (PPST, 1983, Section 4): if $\mathsf{DTIME}(n) = \mathsf{NTIME}(n)$, then padding collapses $\Sigma_4\text{-}\mathsf{TIME}(n)$ into $\mathsf{DTIME}(n)$, giving $\mathsf{NTIME}(n \log^* n) \subseteq \mathsf{DTIME}(n \log^* n) \subseteq \Sigma_4\text{-}\mathsf{TIME}(n) \subseteq \mathsf{NTIME}(n)$ (applying the speedup at $t(n) = n \log^* n$), contradicting the tight nondeterministic time hierarchy theorem.

## Sources

- W. J. Paul, N. Pippenger, E. Szemerédi, and W. T. Trotter, "On determinism versus non-determinism and related problems", *Proceedings of the 24th Annual IEEE Symposium on Foundations of Computer Science (FOCS 1983)*, 429–438, Theorem 3.3 and Section 4.
- J. I. Seiferas, M. J. Fischer, and A. R. Meyer, "Separating nondeterministic time complexity classes", *Journal of the ACM* 25(1) (1978), 146–167 (cited via PPST, 1983, Section 4; not read; unverified).
- S. Žák, "A Turing machine time hierarchy", *Theoretical Computer Science* 26(3) (1983), 327–333 (not read; unverified).
