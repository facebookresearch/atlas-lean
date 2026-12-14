# Two-prover compilation of interactive oracle protocols

Let $V$ be a probabilistic polynomial-time interactive oracle protocol: $V$ interacts with one adaptive prover and queries a second prover that is restricted to a fixed function. Suppose that on inputs of length $n$, the verifier makes at most $q(n)$ oracle queries, where $1\le q(n)\le\mathrm{poly}(n)$, and has the following properties:

- on every yes-instance, an honest prover and oracle make $V$ accept with probability $1$;
- on every no-instance, every prover and fixed oracle make $V$ accept with probability at most $s(n)$, where $1-s(n)\ge 1/\mathrm{poly}(n)$.

Then the language has a two-prover interactive proof with perfect completeness and soundness at most $1/3$.

## Depends on

- [Fortnow–Rompel–Sipser oracle characterization of $\mathrm{MIP}$](mip-equals-oracle-proof-systems.md)

## Sources

- L. Babai, L. Fortnow, and C. Lund, “Non-deterministic exponential time has two-prover interactive protocols”, *Computational Complexity* 1(1):3–40, 1991, Section 2 (the proof of Theorems 2.3 and 2.4, part 1, including the conditional-probability argument) and Section 3.4, [https://doi.org/10.1007/BF01200056](https://doi.org/10.1007/BF01200056).
