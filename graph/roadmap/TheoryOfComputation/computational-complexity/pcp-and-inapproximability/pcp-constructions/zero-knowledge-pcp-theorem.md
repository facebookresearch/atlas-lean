# Zero-Knowledge PCP Theorem

For every language $L \in \mathrm{NP}$ and every query bound $q^* : \mathbb{N} \to \mathbb{N}$ with $1 \le q^*(n) \le 2^{\mathrm{poly}(n)}$, the $\mathrm{NP}$ witness relation for $L$ has constant-query, non-adaptive probabilistically checkable proofs of length $\mathrm{poly}(q^*(n), n)$ (in particular, of polynomial size for every polynomial query bound $q^*$) that are black-box perfect zero knowledge against arbitrary adaptive $q^*$-query-bounded adversaries:

$$
\mathrm{NP} \subseteq \mathrm{PZK\text{-}PCP}[\log n, 1].
$$

Explicitly, for every language $L \in \mathrm{NP}$ and every query bound $q^* : \mathbb{N} \to \mathbb{N}$ with $1 \le q^*(n) \le 2^{\mathrm{poly}(n)}$, there exists a non-adaptive binary PCP system for the $\mathrm{NP}$ witness relation of $L$ (with perfect completeness and soundness error at most $1/2$) of randomness complexity $O(\log(n + 1) + \log q^*(n))$ (hence proof length $\mathrm{poly}(q^*(n), n)$) and query complexity $O(1)$ that is black-box perfect zero knowledge against every adaptive verifier making at most $q^*(n)$ queries to the proof. Moreover, when $q^*$ is polynomially bounded in $n$, the prover is efficient (computable in polynomial time given an $\mathrm{NP}$ witness).

## Proof sketch

Reduce membership in an $\mathrm{NP}$ language $L$ via Cook–Levin to Oracle 3-SAT producing a 3-CNF in $O(\log n)$ variables of size $\mathrm{poly}(n)$ (Theorem 6.2 of the source). Commit to the satisfying assignment using a uniformly random low-degree sumcheck commitment polynomial $\hat{C}$ over a finite field $\mathbb{F}$ of characteristic $2$ (whose evaluations at fewer than $|H|^k$ points are independent of the committed assignment by Lemma 6.8), and attach for each challenge point a robust perfect zero-knowledge PCP of proximity for polynomial summation (Lemma 5.1) to check the arithmetized Oracle 3-SAT constraint without opening the commitment. For any parameter $\tilde{q} \le 2^{\mathrm{poly}(n)}$, this yields a robust non-adaptive $\mathrm{PZK\text{-}PCP}$ for $\mathrm{NP}$ over an alphabet $\Sigma(n)$ of size $\mathrm{poly}(n, \tilde{q})$ with randomness complexity $O(\log n + \log \tilde{q})$ and query complexity $\mathrm{poly}(\log n + \log \tilde{q})$ (Theorem 6.3(i)). Zero-knowledge alphabet reduction via $1$-locally computable proofs and linear-time encodable binary codes reduces the alphabet to $\{0, 1\}$ while preserving robustness and the query bound $\tilde{q}$ (Lemma 3.2 and Lemma 3.5). Finally, choosing $\tilde{q}$ large enough that $\tilde{q}(n) / Q(n) \ge q^*(n)$ (where $Q(n) = \mathrm{poly}(\log n + \log \tilde{q})$ is the outer query complexity; $\tilde{q} = O((q^*)^{1 + \varepsilon})$ suffices for any $\varepsilon > 0$) and applying zero-knowledge proof composition (Theorem 3.7 and Corollary 3.11) with the deterministic, efficient inner PCP of proximity for Circuit Value of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan (CCC 2005, restated as Theorem 3.10) divides the query bound to $\tilde{q}/Q \ge q^*$ while reducing query complexity to $O(1)$ and maintaining black-box perfect zero knowledge (Section 2.3, p. 11).

## Remarks

The source's claims beyond the statement above. For $\mathrm{NEXP}$, Theorem 1 (Section 1, p. 3) and Theorem 7.1(ii) (Section 7, p. 30) of arXiv:2411.07972v1 state that $\mathrm{NEXP} \subseteq \mathrm{PZK\text{-}PCP}[\mathrm{poly}(n), 1]$: every language in $\mathrm{NEXP}$ admits exponential-size, non-adaptive binary PCPs with $O(1)$ query complexity that are black-box perfect zero knowledge against arbitrary adaptive adversaries with query bound $q^*(n) \le 2^{\mathrm{poly}(n)}$.

## Depends on

- [The complexity class NP](../../../complexity-classes/the-classes-p-np-and-conp/np.md)
- [Perfect zero-knowledge probabilistically checkable proofs](perfect-zero-knowledge-pcp.md)

## Informally uses

- [Cook–Levin theorem: SAT is NP-complete](../../../np-completeness/cook-levin/cook-levin-sat-np-complete.md)
- [The sum-check protocol](../../../randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/interactive-proofs/the-sum-check-protocol.md)

## Sources

- Tom Gur, Jack O'Connor and Nicholas Spooner, "A Zero-Knowledge PCP Theorem", *Proceedings of the 57th Annual ACM Symposium on Theory of Computing (STOC 2025)*, ACM, 2025, pp. 986–994, doi:[10.1145/3717823.3718128](https://doi.org/10.1145/3717823.3718128); read in arXiv:2411.07972v1 ([arXiv](https://arxiv.org/abs/2411.07972)), whose numbering is used: Theorem 1 and Theorem 2 (Section 1), Section 2.3 (p. 11, black-box zero knowledge), Lemma 3.2 and Lemma 3.5 (Section 3.1–3.2), Theorem 3.7, Theorem 3.10 and Corollary 3.11 (Section 3.3), Lemma 5.1 (Section 5), Theorem 6.2, Theorem 6.3(i) and Lemma 6.8 (Section 6), and Theorem 7.1 (Section 7).
