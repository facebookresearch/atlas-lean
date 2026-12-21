# QMA(2) vs. QMA (and QMA(2) in PSPACE)

Do two unentangled quantum proofs give a polynomial-time quantum verifier more power than one, that is, is $\mathrm{QMA} \ne \mathrm{QMA}(2)$? A weaker open question asks whether $\mathrm{QMA}(2) \subseteq \mathrm{PSPACE}$; the containments $\mathrm{QMA} \subseteq \mathrm{QMA}(2) \subseteq \mathrm{NEXP}$ are known.

For an integer $k \ge 1$, a language $L$ lies in $\mathrm{QMA}(k)$ when there are polynomials $p, q$ and a polynomial-time uniformly generated family of quantum circuits $V_x$ such that, on input $x$, the circuit $V_x$ receives $k$ registers of $p(|x|)$ qubits each, uses at most $q(|x|)$ gates, and measures one output qubit, with:

- if $x \in L$, there are states $\lvert \psi_1 \rangle, \ldots, \lvert \psi_k \rangle$ such that $V_x$ accepts $\lvert \psi_1 \rangle \otimes \cdots \otimes \lvert \psi_k \rangle$ with probability at least $2/3$;
- if $x \notin L$, then for all states $\lvert \psi_1 \rangle, \ldots, \lvert \psi_k \rangle$ the circuit $V_x$ accepts $\lvert \psi_1 \rangle \otimes \cdots \otimes \lvert \psi_k \rangle$ with probability at most $1/3$.

$\mathrm{QMA} = \mathrm{QMA}(1)$. The soundness condition quantifies only over product states across the $k$ registers; this unentanglement promise is what distinguishes $\mathrm{QMA}(k)$ from $\mathrm{QMA}$ with one register of $k p(|x|)$ qubits.

**Questions.** (a) Does $\mathrm{QMA}(2) = \mathrm{QMA}$ hold? (b) Does $\mathrm{QMA}(2) \subseteq \mathrm{PSPACE}$ hold?

A positive answer to (a) implies a positive answer to (b), because $\mathrm{QMA} \subseteq \mathrm{PP} \subseteq \mathrm{PSPACE}$. Harrow and Montanaro show $\mathrm{QMA}(k) = \mathrm{QMA}(2)$ for every polynomially bounded $k \ge 2$, so two proofs is the general case.

## Depends on

- [QMA for promise problems](../../../quantum-complexity-classes-and-hamiltonians/local-hamiltonian-problem/qmapromise.md)
- [Polynomial space for decision problems](../../../../complexity-classes/time-and-space-complexity-classes/pspace.md)
- [The complexity class NEXP](../../../../complexity-classes/time-and-space-complexity-classes/nexp.md)

## Proof depends on

- [QMA is contained in PP via in-place amplification](../../../quantum-complexity-classes-and-hamiltonians/bounded-error-quantum-polynomial-time-bqp/witness-preserving-amplification-and-black-box-groups/qma-is-contained-in-pp.md)
- [BQP is contained in PSPACE](../../../quantum-complexity-classes-and-hamiltonians/bounded-error-quantum-polynomial-time-bqp/bqp-subset-pspace.md)

## What would settle it

Question (a) is settled positively by a simulation of two unentangled proofs by one proof with polynomial overhead, and negatively by a proof that some $\mathrm{QMA}(2)$ language lies outside $\mathrm{QMA}$. Question (b) is settled positively by a polynomial-space algorithm for the acceptance probability maximized over product states, to inverse-polynomial precision, and negatively by placing a language outside $\mathrm{PSPACE}$ in $\mathrm{QMA}(2)$, which would separate $\mathrm{PSPACE}$ from $\mathrm{NEXP}$.

## Status

As of 2026-12-12, the cited sources pose both questions as open in the versions cited; this page does not certify its present status. Aaronson, Beigi, Drucker, Fefferman and Shor show that 3SAT instances of size $n$ can be verified with $\widetilde{O}(\sqrt{n})$ unentangled proofs of $O(\log n)$ qubits each, and Harrow and Montanaro prove amplification and $\mathrm{QMA}(k) = \mathrm{QMA}(2)$ through a product test.

## Sources

- A. W. Harrow and A. Montanaro, "Testing product states, quantum Merlin-Arthur games and tensor optimization", *Journal of the ACM* 60(1), 2013, arXiv:1001.0017v6.
- S. Aaronson, S. Beigi, A. Drucker, B. Fefferman and P. Shor, "The power of unentanglement", *Theory of Computing* 5, 2009, arXiv:0804.0802v2.
