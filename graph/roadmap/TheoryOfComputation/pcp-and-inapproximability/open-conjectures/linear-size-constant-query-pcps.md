# Constant-query probabilistically checkable proofs of linear length

Every NP statement has a probabilistically checkable proof of quasi-linear length checkable with a constant number of queries. The open question asks whether proof length linear in the size of the input circuit holds with a constant number of queries, constant soundness and perfect completeness.

An instance of Circuit-SAT is a Boolean circuit $\Phi$ of size $n$, counting gates and wires; it is satisfiable if some input makes it output $1$. A PCP for Circuit-SAT of length $\ell(n)$ with $q$ queries is a probabilistic polynomial-time verifier that, given $\Phi$ and oracle access to a proof $\pi \in \{0,1\}^{\ell(n)}$, uses $O(\log n)$ random bits, reads at most $q$ bits of $\pi$, and satisfies: if $\Phi$ is satisfiable, some $\pi$ is accepted with probability $1$; if $\Phi$ is unsatisfiable, every $\pi$ is accepted with probability at most $1/2$.

**Question.** Are there constants $q \in \mathbb{N}$ and $K > 0$ such that Circuit-SAT has a PCP of length $\ell(n) \le K n$ with $q$ queries?

Soundness $1/2$ can be replaced by any constant in $(0, 1)$: repeating the verifier a constant number of times with independent randomness changes $q$ and the randomness by constant factors and leaves the proof length unchanged. The analogous question for $\mathsf{NTIME}(T)$ asks for proofs of length $O(T)$.

## Depends on

- [The PCP theorem: NP = PCP(O(log n), O(1))](../pcp-theorem.md)

## Proof depends on

None.

## What would settle it

A construction of constant-query PCPs of length $O(n)$ for Circuit-SAT with the stated completeness and soundness settles it positively. A proof that every constant-query PCP for Circuit-SAT must have length $\omega(n)$, under a standard assumption or for a natural class of constructions, would point toward a negative answer.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Combining Ben-Sasson and Sudan with Dinur's gap amplification gives constant-query PCPs of length $n \cdot \operatorname{poly}(\log n)$. Ben-Sasson, Kaplan, Kopparty and Meir obtained PCPs of length $O(n)$ for Circuit-SAT when the query complexity is relaxed to $n^{\varepsilon}$. A November 2026 preprint claims constant-query PCPs of length $O(n \log n)$ for Circuit-SAT; it is unrefereed in the version cited.

## Sources

- E. Ben-Sasson, Y. Kaplan, S. Kopparty and O. Meir, "Constant rate PCPs for circuit-SAT with sublinear query complexity", *Journal of the ACM* (2016); ECCC TR13-085, [https://eccc.weizmann.ac.il/report/2013/085/](https://eccc.weizmann.ac.il/report/2013/085/).
- I. Dinur, "The PCP theorem by gap amplification", *Journal of the ACM* 54 (2007), [https://doi.org/10.1145/1236457.1236459](https://doi.org/10.1145/1236457.1236459).
- E. Ben-Sasson and M. Sudan, "Short PCPs with polylog query complexity", *SIAM Journal on Computing* 38 (2008).
- "Constant-query PCPs of length $O(n\log n)$ for Circuit-SAT via code-to-PCP holography", preprint, arXiv:2611.37771v1. The source is an unrefereed preprint.
