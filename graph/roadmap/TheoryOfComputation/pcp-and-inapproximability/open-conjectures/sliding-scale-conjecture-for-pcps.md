# Sliding scale conjecture for probabilistically checkable proofs

The sliding scale conjecture of Bellare, Goldwasser, Lund and Russell asserts that NP has constant-query probabilistically checkable proofs with logarithmic randomness whose soundness error can be as small as an inverse polynomial in the input length, over alphabets of polynomial size.

For a function $\varepsilon(n) \in (0, 1/2]$, a PCP verifier for 3SAT with randomness $r(n)$, $q$ queries, alphabet $\Sigma_n$ and soundness $\varepsilon$ is a polynomial-time algorithm that, on a formula $\varphi$ of size $n$ and with oracle access to a proof $\pi \in \Sigma_n^{\ell}$, uses $r(n)$ random bits, reads $q$ symbols of $\pi$, and accepts or rejects, such that: if $\varphi$ is satisfiable then some $\pi$ is accepted with probability $1$; if $\varphi$ is unsatisfiable then every $\pi$ is accepted with probability at most $\varepsilon(n)$.

**Conjecture (sliding scale).** There are constants $q \in \mathbb{N}$, $c > 0$ and $C \ge 1$ such that for every polynomial-time computable function $\varepsilon$ with $n^{-c} \le \varepsilon(n) \le 1/2$ for all $n \ge 2$, 3SAT has a PCP verifier that on formulas of size $n \ge 2$ uses at most $\lceil C \log_2 n \rceil$ random bits, makes $q$ queries, has an alphabet of size $|\Sigma_n| \le C\,(1/\varepsilon(n))^{C}$, and has soundness $\varepsilon(n)$.

The quantifiers matter: $q$ and $C$ do not depend on $\varepsilon$. The restriction $\varepsilon(n) \le 1/2$ keeps the regime of small soundness error, where the alphabet bound is at least $2$; soundness errors above $1/2$ are covered by the case $\varepsilon = 1/2$. For each fixed constant $\varepsilon$, verifiers with $2$ queries and these parameters follow from the PCP theorem combined with Raz's parallel repetition theorem; the content of the conjecture is that the parameters stay uniform down to $\varepsilon(n) = n^{-c}$. Many formulations take $q = 2$, where a verifier is a two-prover projection game; that version is stronger.

## Depends on

- [The PCP theorem: NP = PCP(O(log n), O(1))](../pcp-theorem.md)

## Proof depends on

None.

## What would settle it

A construction meeting all the parameters simultaneously for $\varepsilon(n) = n^{-c}$ with some fixed $c > 0$ settles it positively. A proof that no such verifier exists unless $\mathsf{P} = \mathsf{NP}$, or an unconditional barrier for a natural class of constructions, would cast doubt on it; no refutation is known.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Moshkovitz and Raz built two-query PCPs with soundness error polynomially small in $\log n$, and Moshkovitz recorded the stronger Projection Games Conjecture together with its consequences for Set Cover. Dinur, Harsha and Kindler achieved polynomially small soundness error with $\operatorname{poly}(\log\log n)$ queries. For constant soundness, Minzer and Zheng proved a near-optimal alphabet-soundness tradeoff for two-query PCPs.

## Sources

- M. Bellare, S. Goldwasser, C. Lund and A. Russell, "Efficient probabilistically checkable proofs and applications to approximation", Proceedings of the 25th ACM Symposium on Theory of Computing (1993).
- D. Moshkovitz, "The projection games conjecture and the NP-hardness of ln n-approximating set-cover", *Theory of Computing* 11 (2015), [author's copy](https://people.csail.mit.edu/dmoshkov/papers/set-cover/set-cover.pdf).
- D. Moshkovitz and R. Raz, "Two-query PCP with subconstant error", *Journal of the ACM* 57 (2010).
- I. Dinur, P. Harsha and G. Kindler, "Polynomially low error PCPs with polyloglog n queries via modular composition", STOC 2015; arXiv:1505.06362.
- D. Minzer and K. Z. Zheng, "Near optimal alphabet-soundness tradeoff PCPs", STOC 2024; arXiv:2404.07441.
