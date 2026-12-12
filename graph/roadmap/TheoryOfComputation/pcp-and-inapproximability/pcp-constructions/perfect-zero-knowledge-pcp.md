# Perfect zero-knowledge probabilistically checkable proofs

Let $\mathcal{R} \subseteq \{0, 1\}^* \times \{0, 1\}^*$ be a binary relation with associated language $\mathcal{L}(\mathcal{R}) = \{x \in \{0, 1\}^* : \exists w,\ (x, w) \in \mathcal{R}\}$, and let $\Sigma = (\Sigma(n))_{n \in \mathbb{N}}$ be a family of finite alphabets. A *probabilistically checkable proof (PCP) system* $(\mathcal{P}, \mathcal{V})$ for $\mathcal{R}$ over $\Sigma$ with randomness complexity $r : \mathbb{N} \to \mathbb{N}$ and query complexity $q : \mathbb{N} \to \mathbb{N}$ consists of a (possibly randomized) prover algorithm $\mathcal{P}$ and a probabilistic polynomial-time oracle verifier $\mathcal{V}$ that, on input $x \in \{0, 1\}^n$ and oracle access to a proof $\pi$ over $\Sigma(n)$, uses at most $r(n)$ random bits and makes at most $q(n)$ queries to $\pi$, satisfying:

- (completeness) for every $(x, w) \in \mathcal{R}$, $\Pr_{\pi \leftarrow \mathcal{P}(x, w)}[\mathcal{V}^\pi(x) = 1] = 1$;
- (soundness) for every $x \notin \mathcal{L}(\mathcal{R})$ and every proof oracle $\pi^*$, $\Pr[\mathcal{V}^{\pi^*}(x) = 1] \le 1/2$.

The PCP system is *efficient* if $\mathcal{P}(x, w)$ runs in polynomial time for every $(x, w) \in \mathcal{R}$. The verifier $\mathcal{V}$ is *non-adaptive* if it has the form $\mathcal{V}^\pi(x; \mu) = D(x, \pi|_{Q(x; \mu)}; \mu)$ for a query algorithm $Q : \{0, 1\}^n \times \{0, 1\}^{r(n)} \to \mathrm{Dom}(\pi)^{q(n)}$ and a decision algorithm $D : \{0, 1\}^n \times \Sigma(n)^{q(n)} \times \{0, 1\}^{r(n)} \to \{0, 1\}$.

For a (possibly malicious) deterministic adaptive oracle algorithm $\mathcal{V}^*$, its *view* $\operatorname{View}_{\mathcal{V}^*, \mathcal{P}}(x, w)$ on input $x$ with oracle access to $\pi \leftarrow \mathcal{P}(x, w)$ consists of the sequence of answers to $\mathcal{V}^*$'s queries to $\pi$ (a randomized verifier is covered by fixing its random tape). For a query bound $q^* : \mathbb{N} \to \mathbb{N}$ with $q^*(n) \ge 1$, the PCP system $(\mathcal{P}, \mathcal{V})$ is *black-box perfect zero knowledge* with query bound $q^*$ if there exists a probabilistic oracle simulator $\operatorname{Sim}$ running in time $\mathrm{poly}(|x|, q^*(|x|))$ (counting each oracle query to $\mathcal{V}^*$ as one step) such that for every deterministic adaptive $q^*$-query-bounded verifier $\mathcal{V}^*$ and every $(x, w) \in \mathcal{R}$, $\operatorname{Sim}^{\mathcal{V}^*}(x)$ is distributed identically to $\operatorname{View}_{\mathcal{V}^*, \mathcal{P}}(x, w)$.

For functions $r, q, q^* : \mathbb{N} \to \mathbb{N}$ with $q^*(n) \ge 1$ and an alphabet family $\Sigma = (\Sigma(n))_{n \in \mathbb{N}}$, the class $\mathrm{PZK\text{-}PCP}_{q^*, \Sigma}[r(n), q(n)]$ is the set of all languages admitting (black-box) perfect zero-knowledge PCPs over $\Sigma$ with randomness complexity $O(r(n))$ (for all sufficiently large $n$), query complexity $O(q(n))$, and query bound $q^*(n)$. The class $\mathrm{PZK\text{-}PCP}[r, q]$ is defined by

$$
\mathrm{PZK\text{-}PCP}[r, q] := \bigcap_{q^*} \mathrm{PZK\text{-}PCP}_{q^*, \{0, 1\}}[r + \log q^*, q],
$$

where the intersection ranges over all functions $q^* : \mathbb{N} \to \mathbb{N}$ with $1 \le q^*(n) \le 2^{p(n)}$ for some polynomial $p$.

## Depends on

None.

## Informally uses

- [Probabilistically checkable proofs](../../complexity-classes/time-and-space-complexity-classes/pcp.md)
- [Promise class PCP(r, q)](../pcp-verifiers-and-local-tests/promise-class-pcp.md)

## Sources

- Tom Gur, Jack O'Connor and Nicholas Spooner, "A Zero-Knowledge PCP Theorem", *Proceedings of the 57th Annual ACM Symposium on Theory of Computing (STOC 2025)*, ACM, 2025, pp. 986–994, doi:[10.1145/3717823.3718128](https://doi.org/10.1145/3717823.3718128); read in arXiv:2411.07972v1 ([arXiv](https://arxiv.org/abs/2411.07972)), whose numbering is used: Section 2.2 (Definitions 2.1 and 2.3) and Section 2.3 (Definitions 2.9–2.12, using the black-box notion of Definition 2.11 and p. 11; simulator runtime $\mathrm{poly}(|x|, q^*)$ as stated explicitly in Definition 2.14, together with the $\mathrm{PolySim}$ runtime of Lemma 6.6).
