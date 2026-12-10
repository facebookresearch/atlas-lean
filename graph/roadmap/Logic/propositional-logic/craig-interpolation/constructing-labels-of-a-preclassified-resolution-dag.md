# Construction time for McMillan labels

Let $\Pi$ be a finite resolution refutation with its [McMillan labels](mcmillan-labels-of-a-resolution-dag.md), where $N$ is the number of vertices of $\Pi$ and $L$ is the total number of literal occurrences in its clauses. The circuit of labels, which shares the gates of common subproofs, can be computed in time $O(N+L)$ and has size $O(N+L)$.

## Depends on

- [McMillan labels of a resolution refutation](mcmillan-labels-of-a-resolution-dag.md)

## Proof depends on

None.

## Sources

- K. L. McMillan, [“Interpolation and SAT-Based Model Checking”](https://mcmil.net/pubs/CAV03.pdf), CAV 2003, §2, the complexity remark immediately after Theorem 2.
