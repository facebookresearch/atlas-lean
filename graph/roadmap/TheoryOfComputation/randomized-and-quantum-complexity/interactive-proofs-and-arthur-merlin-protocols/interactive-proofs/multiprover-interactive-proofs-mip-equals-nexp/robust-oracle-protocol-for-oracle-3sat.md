# Robust oracle protocol for Oracle 3-SAT

Oracle 3-SAT has a probabilistic polynomial-time interactive oracle protocol with perfect completeness and soundness at most $1/3$. An interactive oracle protocol is a two-prover protocol in which one prover may answer adaptively while the second prover is restricted to a fixed function, called the oracle.

## Depends on

- [$\mathrm{NEXP}$-completeness of Oracle 3-SAT](oracle-3sat-nexp-completeness.md)

## Proof depends on

- [Multilinear arithmetization of Oracle 3-SAT](arithmetization-of-oracle-3sat-via-multilinear-extension.md)
- [The sum-check protocol](../sum-check-protocol.md)
- [Independent repetition multiplies acceptance probabilities](../../../../pcp-and-inapproximability/pcp-verifiers-and-local-tests/independent-repetition-of-local-tests.md)
- [Soundness of the Babai–Fortnow–Lund multilinearity test](../../../../../InformationTheory/error-correcting-codes/local-testing-and-decoding/reed-muller-codes-and-local-decoding/soundness-of-the-multilinearity-test.md)
- [Minimum distance of q-ary Reed–Muller codes](../../../../../InformationTheory/error-correcting-codes/local-testing-and-decoding/reed-muller-codes-and-local-decoding/minimum-distance-of-q-ary-reed-muller-codes.md)

## Sources

- L. Babai, L. Fortnow, and C. Lund, “Non-deterministic exponential time has two-prover interactive protocols”, *Computational Complexity* 1(1):3–40, 1991, Section 3.3, Section 4.5, Lemma 7.1, and Section 7.1, [https://doi.org/10.1007/BF01200056](https://doi.org/10.1007/BF01200056).
