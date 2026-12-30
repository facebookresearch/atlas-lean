# FGLSS scaled-down $\mathrm{PCP}$ for $\mathrm{NP}$ and Clique inapproximability

Scaling down $\mathrm{MIP} = \mathrm{NEXP}$ to $\mathrm{NP}$ places $\mathrm{NP}$ inside $\mathrm{PCP}(O(\log n \log\log n), O(\log n \log\log n))$, yielding quasipolynomial hardness of approximating Maximum Clique via the FGLSS graph.

## Statement

Every language $L \in \mathrm{NP}$ admits a probabilistically checkable proof verifier with perfect completeness ($1$), soundness at most $1/2$, randomness complexity $r(n) = O(\log n \log\log n)$, and query complexity $q(n) = O(\log n \log\log n)$:

$$
\mathrm{NP} \subseteq \mathrm{PCP}\bigl(O(\log n \log\log n),\; O(\log n \log\log n)\bigr).
$$

Combined with the FGLSS graph construction (mapping a $\mathrm{PCP}(r, q)$ verifier to a graph whose independence number equals the maximum acceptance count), approximating Maximum Independent Set or Maximum Clique within any constant factor is hard unless $\mathrm{NP} \subseteq \mathrm{DTIME}(n^{O(\log\log n)})$.

## Depends on

- [Promise class PCP(r, q)](../../../../pcp-and-inapproximability/pcp-verifiers-and-local-tests/promise-class-pcp.md)
- [FGLSS graph of a nonadaptive PCP verifier](../../../../pcp-and-inapproximability/pcp-verifiers-and-local-tests/fglss-graph-of-a-pcp-verifier.md)

## Proof depends on

- [Promise class PCP(r, q)](../../../../pcp-and-inapproximability/pcp-verifiers-and-local-tests/promise-class-pcp.md)
- [Babai–Fortnow–Lund theorem: $\mathrm{MIP} = \mathrm{NEXP}$](bfl-mip-equals-nexp.md)
- [Fortnow–Rompel–Sipser oracle characterization of $\mathrm{MIP}$](mip-equals-oracle-proof-systems.md)
- [FGLSS graph of a nonadaptive PCP verifier](../../../../pcp-and-inapproximability/pcp-verifiers-and-local-tests/fglss-graph-of-a-pcp-verifier.md)
- [Independence number of the FGLSS graph equals the best acceptance count](../../../../pcp-and-inapproximability/pcp-verifiers-and-local-tests/fglss-independence-number-equals-acceptance-count.md)
- [Scaled-down low-degree embedding of a 3-SAT witness](scaled-down-low-degree-embedding.md)
- [Scaled-down low-degree testing and sum-check](scaled-down-low-degree-testing-and-sum-check.md)

## Background

- [The PCP theorem: NP = PCP(O(log n), O(1))](../../../../pcp-and-inapproximability/pcp-theorem.md): The optimal PCP theorem sharpens randomness and queries to $O(\log n)$ and $O(1)$.

## Sources

- U. Feige, S. Goldwasser, L. Lovász, S. Safra, and M. Szegedy, "Interactive proofs and the hardness of approximating cliques", *Journal of the ACM* 43(2):268–292, 1996, Theorem 4 and Theorem 5, [https://doi.org/10.1145/226643.226652](https://doi.org/10.1145/226643.226652).
- L. Babai, L. Fortnow, L. A. Levin, and M. Szegedy, "Checking computations in polylogarithmic time", *Proceedings of the 23rd Annual ACM Symposium on Theory of Computing (STOC)*, pp. 21–32, 1991, [https://doi.org/10.1145/103418.103428](https://doi.org/10.1145/103418.103428).
