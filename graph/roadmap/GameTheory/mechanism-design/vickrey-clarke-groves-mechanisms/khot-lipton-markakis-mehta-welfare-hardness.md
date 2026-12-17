# Khot–Lipton–Markakis–Mehta: NP-hardness of approximating submodular welfare beyond 1 − 1/e

For combinatorial auctions in which every bidder has an explicitly given coverage-type monotone submodular valuation, approximating the optimal welfare within a factor better than 1 − 1/e is NP-hard, even when all bidders have the same valuation.

**Theorem (Khot, Lipton, Markakis and Mehta, 2005).** In the submodular welfare problem, $m$ items are partitioned among $n$ players with monotone submodular utility functions $w_i : 2^{[m]} \to \mathbb R_{\ge 0}$ so as to maximize $\sum_i w_i(S_i)$. For every fixed $0 < \varepsilon < 1/e$, unless $\mathrm{P} = \mathrm{NP}$ there is no polynomial-time algorithm that, given an instance whose utility functions are explicit coverage-type submodular functions (each specified by a polynomial-size set system, so that values are computable in polynomial time), outputs an allocation of welfare at least $(1 - 1/e + \varepsilon)$ times the optimum. The hardness holds even when all players have the same utility function.

## Expansion

The theorem is a complexity-theoretic lower bound for succinctly represented valuations and is distinct from the information-theoretic value-query lower bound of Mirrokni, Schapira and Vondrák, which reaches the same threshold $1 - 1/e$ without assuming $\mathrm{P} \ne \mathrm{NP}$ but uses valuations that are not exactly of coverage type. The threshold is tight: Vondrák's continuous greedy algorithm achieves $1 - 1/e - o(1)$ with value queries. The hardness does not extend to the demand-oracle model, in which a factor strictly better than $1 - 1/e$ is achievable; on the hard instances, demand queries are themselves NP-hard to answer.

Key unstated prerequisites needed before this node is ready for formalization:

- Monotone submodular set functions and coverage-type functions given by explicit set systems.
- Polynomial-time reductions and gap-preserving hardness of approximation for maximization problems.
- The original reduction of the source and its coverage instances, including the case of identical utility functions.

## Depends on

- [Normalized monotone valuations with diminishing marginal values are XOS](../combinatorial-auctions/is-xos-of-diminishing-marginal.md)

## Proof depends on

- [Normalized monotone valuations with diminishing marginal values are XOS](../combinatorial-auctions/is-xos-of-diminishing-marginal.md)

## Sources

- Subhash Khot, Richard J. Lipton, Evangelos Markakis and Aranyak Mehta, "Inapproximability Results for Combinatorial Auctions with Submodular Utility Functions", *Algorithmica* 52(1), 2008, 3–18, [https://doi.org/10.1007/s00453-007-9105-7](https://doi.org/10.1007/s00453-007-9105-7) (main hardness theorem).
- Subhash Khot, Richard J. Lipton, Evangelos Markakis and Aranyak Mehta, "Inapproximability Results for Combinatorial Auctions with Submodular Utility Functions", *Internet and Network Economics (WINE 2005)*, Lecture Notes in Computer Science 3828, 2005, 92–101, [https://doi.org/10.1007/11600930_10](https://doi.org/10.1007/11600930_10) (conference version).
- Jan Vondrák, "Optimal approximation for the submodular welfare problem in the value oracle model", *Proceedings of the 40th Annual ACM Symposium on Theory of Computing (STOC 2008)*, 2008, 67–74, [https://doi.org/10.1145/1374376.1374389](https://doi.org/10.1145/1374376.1374389) (description of this hardness result in Section 1, introduction to the Submodular Welfare Problem).
- Vahab Mirrokni, Michael Schapira and Jan Vondrák, "Tight information-theoretic lower bounds for welfare maximization in combinatorial auctions", *Proceedings of the 9th ACM Conference on Electronic Commerce (EC 2008)*, 2008, 70–77, [https://doi.org/10.1145/1386790.1386805](https://doi.org/10.1145/1386790.1386805) (description of this hardness result in Section 2, remarks after Corollary 2.2).
