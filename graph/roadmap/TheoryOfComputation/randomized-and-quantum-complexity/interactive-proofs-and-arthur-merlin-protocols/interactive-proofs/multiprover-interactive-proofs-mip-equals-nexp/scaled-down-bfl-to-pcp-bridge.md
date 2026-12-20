# FGLSS scaled-down $\mathrm{PCP}$ for $\mathrm{NP}$ and Clique inapproximability

Scaling down $\mathrm{MIP} = \mathrm{NEXP}$ to $\mathrm{NP}$ places $\mathrm{NP}$ inside $\mathrm{PCP}(O(\log n \log\log n), O(\log n \log\log n))$, yielding quasipolynomial hardness of approximating Maximum Clique via the FGLSS graph.

## Statement

Every language $L \in \mathrm{NP}$ admits a probabilistically checkable proof verifier with perfect completeness ($1$), soundness at most $1/2$, randomness complexity $r(n) = O(\log n \log\log n)$, and query complexity $q(n) = O(\log n \log\log n)$:

$$
\mathrm{NP} \subseteq \mathrm{PCP}\bigl(O(\log n \log\log n),\; O(\log n \log\log n)\bigr).
$$

Combined with the FGLSS graph construction (mapping a $\mathrm{PCP}(r, q)$ verifier to a graph whose independence number equals the maximum acceptance count), approximating Maximum Independent Set or Maximum Clique within any constant factor is hard unless $\mathrm{NP} \subseteq \mathrm{DTIME}(n^{O(\log\log n)})$.

## Expansion

Decompose the BFLS / FGLSS scaled-down $\mathrm{MIP}$-to-$\mathrm{PCP}$ proof into three steps:

1. *Scaled-down low-degree embedding*: encode a 3-SAT witness of size $n$ as a low-degree multivariate polynomial over a grid $H^m$ with $|H| = O(\log\log n)$ and $m = O(\log n / \log\log\log n)$ (following FGLSS Theorem 4), reducing the arithmetization dimension from $\mathrm{poly}(n)$ to logarithmic scale.
2. *Low-degree testing and sum-check*: run the FGLSS low-degree test and sum-check protocol over a finite field of size $\mathrm{poly}(m |H|)$, requiring $O(\log n \log\log n)$ random bits and $O(\log n \log\log n)$ query bits.
3. *FGLSS graph corollary*: apply the FGLSS graph independence-number identity to convert the soundness gap into hardness of constant-factor Maximum Independent Set / Clique approximation unless $\mathrm{NP} \subseteq \mathrm{DTIME}(n^{O(\log\log n)})$.

## Depends on

- [Promise class PCP(r, q)](../../../../computational-complexity/pcp-and-inapproximability/pcp-verifiers-and-local-tests/promise-class-pcp.md)
- [FGLSS graph of a nonadaptive PCP verifier](../../../../computational-complexity/pcp-and-inapproximability/pcp-verifiers-and-local-tests/fglss-graph-of-a-pcp-verifier.md)

## Proof depends on

- [Promise class PCP(r, q)](../../../../computational-complexity/pcp-and-inapproximability/pcp-verifiers-and-local-tests/promise-class-pcp.md)
- [Babai–Fortnow–Lund theorem: $\mathrm{MIP} = \mathrm{NEXP}$](bfl-mip-equals-nexp.md)
- [Fortnow–Rompel–Sipser oracle characterization of $\mathrm{MIP}$](mip-equals-oracle-proof-systems.md)
- [FGLSS graph of a nonadaptive PCP verifier](../../../../computational-complexity/pcp-and-inapproximability/pcp-verifiers-and-local-tests/fglss-graph-of-a-pcp-verifier.md)
- [Independence number of the FGLSS graph equals the best acceptance count](../../../../computational-complexity/pcp-and-inapproximability/pcp-verifiers-and-local-tests/fglss-independence-number-equals-acceptance-count.md)

## Background

- [The PCP theorem: NP = PCP(O(log n), O(1))](../../../../computational-complexity/pcp-and-inapproximability/pcp-theorem.md): The optimal PCP theorem sharpens randomness and queries to $O(\log n)$ and $O(1)$.

## Sources

- U. Feige, S. Goldwasser, L. Lovász, S. Safra, and M. Szegedy, "Interactive proofs and the hardness of approximating cliques", *Journal of the ACM* 43(2):268–292, 1996, Theorem 4 and Theorem 5, [https://doi.org/10.1145/226643.226652](https://doi.org/10.1145/226643.226652).
- L. Babai, L. Fortnow, L. A. Levin, and M. Szegedy, "Checking computations in polylogarithmic time", *Proceedings of the 23rd Annual ACM Symposium on Theory of Computing (STOC)*, pp. 21–32, 1991, [https://doi.org/10.1145/103418.103428](https://doi.org/10.1145/103418.103428).
