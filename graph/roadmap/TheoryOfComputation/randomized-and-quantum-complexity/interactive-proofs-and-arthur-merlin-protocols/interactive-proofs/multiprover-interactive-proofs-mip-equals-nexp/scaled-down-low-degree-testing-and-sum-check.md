# Scaled-down low-degree testing and sum-check

In [FGLSS scaled-down $\mathrm{PCP}$ for $\mathrm{NP}$ and Clique inapproximability](scaled-down-bfl-to-pcp-bridge.md): *Low-degree testing and sum-check*: run the FGLSS low-degree test and sum-check protocol over a finite field of size $\mathrm{poly}(m |H|)$, requiring $O(\log n \log\log n)$ random bits and $O(\log n \log\log n)$ query bits.

## Depends on

- [Promise class PCP(r, q)](../../../../pcp-and-inapproximability/pcp-verifiers-and-local-tests/promise-class-pcp.md)
- [The sum-check protocol](../the-sum-check-protocol.md)
- [Scaled-down low-degree embedding of a 3-SAT witness](scaled-down-low-degree-embedding.md)

## Proof depends on

None.

## Expansion

This page becomes ready once:

- The precise statement of the test and of the sum-check step, with their field size, randomness and query bounds, from a source check of FGLSS 1996 (Theorem 4 and Theorem 5, as the [node page](scaled-down-bfl-to-pcp-bridge.md) cites them) (statement prerequisite; not yet stated)

## Sources

- U. Feige, S. Goldwasser, L. Lovász, S. Safra, and M. Szegedy, "Interactive proofs and the hardness of approximating cliques", *Journal of the ACM* 43(2):268–292, 1996, Theorem 4 and Theorem 5, doi 10.1145/226643.226652 (not read; unverified).
