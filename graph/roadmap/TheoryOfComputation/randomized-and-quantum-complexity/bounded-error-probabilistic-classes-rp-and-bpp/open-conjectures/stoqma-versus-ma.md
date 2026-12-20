# StoqMA vs. MA

Is $\mathrm{StoqMA} = \mathrm{MA}$? StoqMA is the Merlin–Arthur class whose verifier applies only classical reversible gates and measures in the $\lvert \pm \rangle$ basis, matching stoquastic local Hamiltonians, which have no sign problem; MA is contained in StoqMA, and whether the converse holds is open.

Following Bravyi, Bessen and Terhal, a StoqMA verifier for inputs $x$ of length $n$ is a polynomial-time uniformly generated circuit that acts on a witness register of $w(n)$ qubits, $n_0(n)$ ancillas in state $\lvert 0 \rangle$ and $n_+(n)$ ancillas in state $\lvert + \rangle$, applies polynomially many gates from $\{X, \mathrm{CNOT}, \mathrm{Toffoli}\}$, and measures its first output qubit in the basis $\{\lvert + \rangle, \lvert - \rangle\}$, accepting on outcome $+$. A language $L$ lies in $\mathrm{StoqMA}$ when, for some such verifier and polynomial-time computable thresholds $a(n) > b(n)$ with $a(n) - b(n) \ge 1/\mathrm{poly}(n)$:

- if $x \in L$, some witness state is accepted with probability at least $a(n)$;
- if $x \notin L$, every witness state is accepted with probability at most $b(n)$.

$\mathrm{MA}$ is the class of languages with a classical polynomial-length witness checked by a probabilistic polynomial-time verifier with error at most $1/3$.

**Question.** Does $\mathrm{StoqMA} \subseteq \mathrm{MA}$ hold, so that $\mathrm{StoqMA} = \mathrm{MA}$?

The gap $a - b$ is only required to be inverse-polynomial, and the thresholds are not fixed constants.

## Depends on

- [The class MA (Merlin–Arthur)](../../../complexity-classes/time-and-space-complexity-classes/ma.md)
- [Qudit local Hamiltonians, frustration-freeness and spectral gap](../../../../QuantumInformation/quantum-states-distances-and-entropy/lieb-robinson-bounds-and-area-laws/qudit-frustration-free-hamiltonian-and-spectral-gap.md)

## Proof depends on

- [MA is contained in AM](../../interactive-proofs-and-arthur-merlin-protocols/arthur-merlin-and-merlin-arthur-classes/ma-subset-am.md)
- [The 2-local Hamiltonian problem is QMA-complete](../../quantum-complexity-classes-and-hamiltonians/local-hamiltonian-problem/local-hamiltonian-qma-complete.md)

## What would settle it

A positive answer is an MA verifier for every StoqMA language, for instance a classical randomized simulation of StoqMA verifiers with polynomial overhead. A negative answer is a proof that some StoqMA language lies outside MA. Relativized or conditional separations are evidence but do not settle the unrelativized question.

## Status

As of 2026-12-12, the cited sources pose the relation between StoqMA and MA as open in the versions cited; this page does not certify its present status. Bravyi, DiVincenzo, Oliveira and Terhal show that the stoquastic local Hamiltonian problem lies in AM and that its 2-local version is MA-hard. Bravyi, Bessen and Terhal, in an unrefereed preprint, place StoqMA between MA and SBP.

## Sources

- S. Bravyi, D. P. DiVincenzo, R. I. Oliveira and B. M. Terhal, "The complexity of stoquastic local Hamiltonian problems", *Quantum Information and Computation* 8(5), 2008, arXiv:quant-ph/0606140v4.
- S. Bravyi, A. J. Bessen and B. M. Terhal, "Merlin-Arthur games and stoquastic complexity", preprint, arXiv:quant-ph/0611021 (unrefereed; cited for the definition of StoqMA and the question it poses).
