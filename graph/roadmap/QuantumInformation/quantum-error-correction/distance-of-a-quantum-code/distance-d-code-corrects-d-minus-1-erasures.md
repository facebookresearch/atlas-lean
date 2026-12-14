# A code of distance $d$ corrects $d - 1$ erasures

Let $P$ be an orthogonal projector ($P^{\mathsf H} = P$ and $P P = P$) onto a code on $n$ qubits with [distance at least $d$](has-distance-at-least.md), and let $L \subseteq \{1, \dots, n\}$ be a set of at most $d - 1$ positions, where $d - 1$ is computed in the natural numbers. Then the family of all errors acting only on the known positions $L$, that is [every matrix on the qubits in $L$ extended by the identity on the other qubits](on-qubits.md), is [correctable](../knill-laflamme-conditions/is-correctable.md) on the code, by one recovery channel: a code of distance $d$ corrects $d - 1$ erasures, such as qubits that were lost and replaced. In particular the recovery does not depend on a choice of local Kraus family.

## Sources

- J. Preskill, *Lecture Notes for Physics 229: Quantum Information and Computation*, Chapter 7 "Quantum Error Correction" (Caltech, 1998; https://www.preskill.caltech.edu/ph229/notes/chap7.pdf), Section 7.3.2.
- D. Gottesman, *Stabilizer codes and quantum error correction*, PhD thesis, California Institute of Technology (1997), arXiv:quant-ph/9705052, Section 2.3, the paragraph on located errors.
- M. Grassl, Th. Beth and T. Pellizzari, *Codes for the quantum erasure channel*, Phys. Rev. A 56 (1997), 33–38, arXiv:quant-ph/9610042, Section III.A of the journal article (the conditions on codes for the erasure channel; numbered differently in the arXiv version).
