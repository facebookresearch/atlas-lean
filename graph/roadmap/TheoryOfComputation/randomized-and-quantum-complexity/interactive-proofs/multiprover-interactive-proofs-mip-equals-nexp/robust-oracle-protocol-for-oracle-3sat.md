# Robust oracle protocol for Oracle 3-SAT

Every Oracle 3-SAT instance has a probabilistic polynomial-time interactive oracle protocol with perfect completeness and soundness at most $1/3$. The protocol has one adaptive prover and query access to one fixed oracle $\pi$ that purports to be the multilinear extension of a satisfying Boolean assignment.

The verifier first runs the Babai–Fortnow–Lund axis-parallel multilinearity test on $\pi$. It then runs sum-check on the arithmetized Oracle 3-SAT identities: the clause-violation identity and the Boolean-value identity $g(i)(1-g(i))=0$. The values of the corrected multilinear polynomial needed by the final sum-check test are obtained from $\pi$ by random-line self-correction.

For a satisfiable instance, the multilinear extension of a satisfying Boolean oracle and the honest prover make every test accept. Conversely, passing the multilinearity test with sufficiently high probability makes $\pi$ close to a unique multilinear polynomial $g$. Self-correction recovers the values of $g$ with high probability, and robust sum-check soundness then forces the arithmetized identities to hold for $g$. Their Boolean-value part makes the restriction of $g$ to the Boolean cube a Boolean oracle, and their clause part makes that oracle satisfy the instance. Choosing the field and test parameters polynomially large and repeating independently makes the total soundness error at most $1/3$ while preserving perfect completeness.

## Depends on

- [$\mathrm{NEXP}$-completeness of Oracle 3-SAT](oracle-3sat-nexp-completeness.md)
- [Multilinear arithmetization of Oracle 3-SAT](arithmetization-of-oracle-3sat-via-multilinear-extension.md)
- [Random-line self-correction of a near-multilinear oracle](self-correction-of-near-multilinear-oracles.md)
- [The sum-check protocol](../the-sum-check-protocol.md)
- [Soundness of the Babai–Fortnow–Lund multilinearity test](../../../../InformationTheory/error-correcting-codes/reed-muller-codes-and-local-decoding/soundness-of-the-multilinearity-test.md)

## Proof depends on

- [$\mathrm{NEXP}$-completeness of Oracle 3-SAT](oracle-3sat-nexp-completeness.md)
- [Multilinear arithmetization of Oracle 3-SAT](arithmetization-of-oracle-3sat-via-multilinear-extension.md)
- [Random-line self-correction of a near-multilinear oracle](self-correction-of-near-multilinear-oracles.md)
- [The sum-check protocol](../the-sum-check-protocol.md)
- [Soundness of the Babai–Fortnow–Lund multilinearity test](../../../../InformationTheory/error-correcting-codes/reed-muller-codes-and-local-decoding/soundness-of-the-multilinearity-test.md)

## Sources

- L. Babai, L. Fortnow, and C. Lund, “Non-deterministic exponential time has two-prover interactive protocols”, *Computational Complexity* 1(1):3–40, 1991, Lemma 3.5, Sections 4.3–4.5, Theorem 4.6, and Section 7.1, [https://doi.org/10.1007/BF01200056](https://doi.org/10.1007/BF01200056).
