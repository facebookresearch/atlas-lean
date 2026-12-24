# A code of distance $d$ corrects $d - 1$ erasures

Let $n,d$ be nonnegative integers and $P$ the orthogonal projector onto an $n$-qubit code
of [distance at least $d$](has-distance-at-least.md). Let $L$ be a known set of at most
$d-1$ qubit positions. If $d=0$, the bound is zero, so $L$ is empty.

For each complex matrix $M$ on the qubits in $L$, let $E_M$ be its
[extension by the identity](on-qubits.md) on the other qubits. The family of all $E_M$ is
[correctable](../knill-laflamme-conditions/is-correctable.md) on the code by a single
recovery channel that may depend on $L$ but not on $M$. Here an erasure describes the
error on the register after the missing qubits have been replaced.

## Sources

- J. Preskill, *Lecture Notes for Physics 229: Quantum Information and Computation*, Chapter 7 "Quantum Error Correction" (Caltech, 1998), Section 7.3.2 (not read; unverified).
