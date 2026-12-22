# Williams: bounded fan-in circuits of size s have branching programs of size 2^{O(sqrt(s) polylog s)}

There is a universal integer `k ≥ 1` such that
every nonempty well-formed circuit of size `s ≥ n` on `n` inputs over NOT, AND, OR and Boolean
constants, with fan-in at most two, has a single equivalent branching program of size at most
`2 ^ (k * sqrt s * (log s) ^ k)`. Circuit size counts all listed gates, including input and
constant gates; the last gate is the designated output. The logarithm is the natural logarithm.

Program size counts all query entries, with the two fixed Boolean exits represented as labels.
No lower-size cutoff or regularized logarithm is used. `IsModFree` restricts the gate basis to
NOT, AND, OR and Boolean constants. Correctness means agreement with the last gate on every input
assignment.

## Proof sketch

Pippenger's simulation evaluates a size-$s$ circuit on a multitape Turing machine in time $s\cdot\mathrm{poly}(\log s)$. Recall Williams' theorem that time-$t$ multitape machines run in space $O(\sqrt{t\log t})$, obtained by reducing block-respecting computations to implicit Tree Evaluation and applying the Cook–Mertz procedure; composing the two gives space $\sqrt{s}\,\mathrm{poly}(\log s)$, and the branching program bound follows from the standard conversion of space-$S$ machines to programs of size $2^{O(S)}$.

## Expansion

Statement prerequisites:

- [The Circuit Value Problem](../../../computational-complexity/reductions-and-completeness/completeness-other-classes/circuit-value-problem/cvp-dec.md)
- [Deterministic space classes on multi-tape machines](../../machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/dspace.md)

Proof prerequisites:

- [Deterministic time classes on multi-tape machines](../../machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/dtime.md)

## Sources

- Ryan Williams, "Simulating Time With Square-Root Space", STOC (2025), arXiv:2502.17779, ECCC TR25-017.
- Yakov Shalunov, "Improved Bounds on the Space Complexity of Circuit Evaluation", CCC (2026), arXiv:2504.20950.
