# NP vs. BQP

Is $\mathrm{NP} \subseteq \mathrm{BQP}$, that is, can uniform polynomial-size bounded-error quantum circuits decide every language in NP, equivalently some NP-complete language? The conjecture is that $\mathrm{NP} \not\subseteq \mathrm{BQP}$; relative to a random oracle, NP is not contained in BQP with probability one.

$\mathrm{NP}$ is the class of languages with polynomial-time verifiers for polynomial-length certificates, and $\mathrm{BQP}$ is the class of languages decided with error at most $1/3$ by polynomial-time uniform families of polynomial-size quantum circuits over a fixed universal gate set. Because $\mathrm{BQP}$ is closed under polynomial-time many-one reductions, $\mathrm{NP} \subseteq \mathrm{BQP}$ holds if and only if one NP-complete language, such as Boolean satisfiability, lies in $\mathrm{BQP}$.

**Conjecture.** $\mathrm{NP} \not\subseteq \mathrm{BQP}$.

Since $\mathrm{P} \subseteq \mathrm{BQP}$, an unconditional proof of the conjecture implies $\mathrm{P} \ne \mathrm{NP}$. The question concerns worst-case decision of languages; algorithms that succeed only on average, or only for promise versions with large gaps, do not decide it.

## Depends on

- [The complexity class NP](../../../complexity-classes/the-classes-p-np-and-conp/np.md)
- [BQP](../../../complexity-classes/time-and-space-complexity-classes/bqp.md)

## Proof depends on

- [BPP is contained in BQP](../../quantum-complexity-classes-and-hamiltonians/bounded-error-quantum-polynomial-time-bqp/bpp-subset-bqp.md)
- [BQP is contained in PP](../../quantum-complexity-classes-and-hamiltonians/bounded-error-quantum-polynomial-time-bqp/bqp-subset-pp.md)
- [Raz-Tal: an oracle relative to which BQP is not contained in PH](../../../computational-complexity/hierarchy-theorems-and-barriers/forrelation-and-bqp-versus-ph/oracle-separation-of-bqp-and-ph.md)

## What would settle it

A refutation is a polynomial-time bounded-error quantum algorithm for an NP-complete language. A proof is a demonstration that some NP language is outside $\mathrm{BQP}$, which would also prove $\mathrm{P} \ne \mathrm{NP}$. By the oracle result of Bennett, Bernstein, Brassard and Vazirani, quantum algorithms that use an NP verifier only as a black box need exponentially many queries, so a refutation must exploit the structure of a specific problem.

## Status

As of 2026-12-12, the cited sources pose the question as open in the versions cited; this page does not certify its present status. Bennett, Bernstein, Brassard and Vazirani show that relative to a random oracle, with probability one, NP is not contained in BQP, and that unstructured search needs order $2^{n/2}$ quantum queries.

## Sources

- C. H. Bennett, E. Bernstein, G. Brassard and U. Vazirani, "Strengths and weaknesses of quantum computing", *SIAM Journal on Computing* 26(5), 1997, arXiv:quant-ph/9701001v1.
- E. Bernstein and U. Vazirani, "Quantum complexity theory", *SIAM Journal on Computing* 26(5), 1997.
- S. Aaronson, "BQP and the polynomial hierarchy", *Proceedings of the 42nd ACM STOC*, 2010, arXiv:0910.4698.
