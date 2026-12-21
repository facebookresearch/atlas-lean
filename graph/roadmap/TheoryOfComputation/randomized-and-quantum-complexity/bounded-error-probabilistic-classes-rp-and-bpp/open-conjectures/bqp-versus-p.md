# BQP vs. P (Unconditional Quantum Computational Advantage)

Is $\mathrm{P} \ne \mathrm{BQP}$, that is, is some language decided by uniform polynomial-size bounded-error quantum circuits but by no deterministic polynomial-time Turing machine? Since $\mathrm{BQP} \subseteq \mathrm{PSPACE}$, an unconditional proof would also separate $\mathrm{P}$ from $\mathrm{PSPACE}$.

Here $\mathrm{P}$ is the class of languages decided by deterministic Turing machines in polynomial time, and $\mathrm{BQP}$ is the class of languages $L$ for which a polynomial-time algorithm maps each input $x$ to a quantum circuit of polynomially many gates from a fixed finite universal set that, run on $\lvert x \rangle \lvert 0 \cdots 0 \rangle$ and measured on one output qubit, accepts with probability at least $2/3$ when $x \in L$ and at most $1/3$ when $x \notin L$. The inclusions $\mathrm{P} \subseteq \mathrm{BPP} \subseteq \mathrm{BQP} \subseteq \mathrm{PSPACE}$ hold.

**Conjecture.** $\mathrm{BQP} \not\subseteq \mathrm{P}$: there is a language $L \in \mathrm{BQP}$ with $L \notin \mathrm{P}$.

The page concerns languages (total decision problems), not promise problems or sampling tasks. The stronger statement $\mathrm{BQP} \not\subseteq \mathrm{BPP}$ implies the conjecture, because $\mathrm{P} \subseteq \mathrm{BPP}$.

## Depends on

- [BQP](../../../complexity-classes/time-and-space-complexity-classes/bqp.md)
- [The complexity class P](../../../complexity-classes/the-classes-p-np-and-conp/p.md)

## Proof depends on

- [BPP is contained in BQP](../../quantum-complexity-classes-and-hamiltonians/bounded-error-quantum-polynomial-time-bqp/bpp-subset-bqp.md)
- [BQP is contained in PSPACE](../../quantum-complexity-classes-and-hamiltonians/bounded-error-quantum-polynomial-time-bqp/bqp-subset-pspace.md)
- [Bounded-error quantum polynomial time is independent of the universal gate set](../../../../QuantumInformation/quantum-operations/solovay-kitaev-gate-compilation/bqp-is-independent-of-the-universal-gate-set.md)

## What would settle it

A proof of the conjecture exhibits a language in $\mathrm{BQP}$ together with a proof that no deterministic polynomial-time machine decides it; by $\mathrm{BQP} \subseteq \mathrm{PSPACE}$ such a proof also shows $\mathrm{P} \ne \mathrm{PSPACE}$. A refutation is a deterministic polynomial-time simulation deciding every $\mathrm{BQP}$ language. Oracle separations and separations of sampling or promise problems do not settle it.

## Status

As of 2026-12-12, the cited sources treat the relation between $\mathrm{BQP}$ and classical polynomial time as open in the versions cited; this page does not certify its present status. Bernstein and Vazirani place $\mathrm{BQP}$ inside $\mathrm{P}^{\#\mathrm{P}}$ and give oracle evidence for a separation; relative to oracles, $\mathrm{BQP}$ is not even contained in the polynomial hierarchy (Raz and Tal).

## Sources

- E. Bernstein and U. Vazirani, "Quantum complexity theory", *SIAM Journal on Computing* 26(5), 1997.
- C. H. Bennett, E. Bernstein, G. Brassard and U. Vazirani, "Strengths and weaknesses of quantum computing", *SIAM Journal on Computing* 26(5), 1997, arXiv:quant-ph/9701001v1.
- R. Raz and A. Tal, "Oracle separation of BQP and PH", *Journal of the ACM* 69(4), 2022, doi:10.1145/3530258.
