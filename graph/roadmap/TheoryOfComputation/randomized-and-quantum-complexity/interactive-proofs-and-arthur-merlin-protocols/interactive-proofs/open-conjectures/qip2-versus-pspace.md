# QIP(2) vs. PSPACE

Is every language in PSPACE decided by a two-message quantum interactive proof, that is, is $\mathrm{QIP}(2) = \mathrm{PSPACE}$? Three messages already give all of $\mathrm{QIP} = \mathrm{PSPACE}$, and Jain, Upadhyay and Watrous prove $\mathrm{QIP}(2) \subseteq \mathrm{PSPACE}$, so the open part is the reverse inclusion.

$\mathrm{QIP}(m)$ is the class of languages decided by a polynomial-time uniformly generated quantum verifier that exchanges at most $m$ quantum messages of polynomially many qubits with a computationally unbounded quantum prover, with completeness $2/3$ (some prover makes the verifier accept every $x \in L$ with probability at least $2/3$) and soundness $1/3$ (every prover makes it accept every $x \notin L$ with probability at most $1/3$). In a two-message protocol the verifier sends the first message and the prover replies; one message is the setting of QMA.

**Question.** Does $\mathrm{PSPACE} \subseteq \mathrm{QIP}(2)$ hold, so that $\mathrm{QIP}(2) = \mathrm{PSPACE}$?

The question concerns languages and the exact message count $2$; the analogous classes with three or more messages all equal $\mathrm{PSPACE}$.

## Depends on

- [Message-bounded quantum interactive proof classes QIP(m)](../quantum-interactive-proofs-in-polynomial-space/message-bounded-quantum-interactive-proof-classes.md)
- [Polynomial space for decision problems](../../../../complexity-classes/time-and-space-complexity-classes/pspace.md)

## Proof depends on

- [Jain-Upadhyay-Watrous: QIP(2) is contained in PSPACE](../quantum-interactive-proofs-in-polynomial-space/two-message-quantum-proofs-in-polynomial-space.md)
- [Kitaev-Watrous: quantum interactive proofs parallelize to three messages](../quantum-interactive-proofs-in-polynomial-space/kitaev-watrous-three-message-parallelization.md)
- [QIP = PSPACE](../quantum-interactive-proofs-in-polynomial-space/qip-equals-pspace.md)

## What would settle it

A positive answer is a two-message quantum interactive proof, with polynomial-time verifier and constant completeness-soundness gap, for a PSPACE-complete language. A negative answer is a proof that $\mathrm{QIP}(2)$ is properly contained in $\mathrm{PSPACE}$, for instance by placing $\mathrm{QIP}(2)$ in the polynomial hierarchy or another class not known to contain $\mathrm{PSPACE}$ together with a separation. Results for three messages or for multiple provers do not settle it.

## Status

As of 2026-12-12, the cited sources pose the exact power of two-message quantum interactive proofs as open in the versions cited; this page does not certify its present status. Jain, Upadhyay and Watrous prove $\mathrm{QIP}(2) \subseteq \mathrm{PSPACE}$ with a parallel algorithm for a class of semidefinite programs, and Jain, Ji, Upadhyay and Watrous extend the method to $\mathrm{QIP} = \mathrm{PSPACE}$. On 2026-11-23 Yupan Liu posted an unrefereed preprint, arXiv:2611.31236v1, claiming $\mathrm{QIP}(2) = \mathrm{PSPACE}$ through two-message protocols in which the verifier sends halves of EPR pairs; as of 2026-12-12 no refereed acceptance of it has been verified, and this page does not rely on it.

## Sources

- R. Jain, S. Upadhyay and J. Watrous, "Two-message quantum interactive proofs are in PSPACE", *Proceedings of the 50th IEEE FOCS*, 2009, arXiv:0905.1300.
- R. Jain, Z. Ji, S. Upadhyay and J. Watrous, "QIP = PSPACE", *Journal of the ACM* 58(6), 2011, arXiv:0907.4737.
- Y. Liu, "Two messages suffice for quantum interactive proof systems", preprint, 2026, arXiv:2611.31236v1 (unrefereed; cited only for the dated status note).
