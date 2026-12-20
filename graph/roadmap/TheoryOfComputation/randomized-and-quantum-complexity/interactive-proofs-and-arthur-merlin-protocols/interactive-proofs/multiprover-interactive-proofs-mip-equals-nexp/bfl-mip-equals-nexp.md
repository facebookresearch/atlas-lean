# Babai–Fortnow–Lund theorem: $\mathrm{MIP} = \mathrm{NEXP}$

The class of languages with classical multi-prover interactive proofs equals nondeterministic exponential time, $\mathrm{MIP} = \mathrm{NEXP}$, proved by combining Oracle 3-SAT arithmetization, the multilinearity test, and the sum-check protocol.

## Statement

Multi-prover interactive proofs capture exactly nondeterministic exponential time:

$$
\mathrm{MIP} = \mathrm{NEXP}.
$$

In fact, every language in $\mathrm{NEXP}$ admits a two-prover interactive proof system with perfect completeness ($1$) and soundness at most $1/3$.

## Expansion

Complete the Babai–Fortnow–Lund proof from its verified ingredients in four steps:

1. *Oracle-model protocol for Oracle 3-SAT*: given an oracle $\pi$ purportedly encoding the multilinear extension $\tilde{A} : \mathbb{F}^m \to \mathbb{F}$ of a satisfying assignment $A$, run the Babai–Fortnow–Lund multilinearity test on $\pi$ and a Boolean-value consistency test $\tilde{A}(i)(1 - \tilde{A}(i)) = 0$.
2. *Self-correction of near-multilinear oracles*: use the soundness theorem of the multilinearity test (with its per-direction hypotheses and dimension-dependent bound) to show that an oracle $\pi$ passing the test with high probability agrees on most of $\mathbb{F}^m$ with a unique multilinear polynomial $g$, and that random line queries recover $g(x)$ with high probability.
3. *Sum-check verification against self-corrected oracle*: run the sum-check protocol on the arithmetized zero-sum identity for the Oracle 3-SAT formula $\psi$, evaluating the three final $\tilde{A}$ calls via self-corrected queries to $\pi$.
4. *Two-prover compilation*: apply the Fortnow–Rompel–Sipser oracle-to-two-prover simulation to conclude $\mathrm{NEXP} \subseteq \mathrm{MIP}$, combining with $\mathrm{MIP} \subseteq \mathrm{NEXP}$.

## Depends on

- [Upper bound $\mathrm{MIP} \subseteq \mathrm{NEXP}$](mip-contained-in-nexp.md)
- [Fortnow–Rompel–Sipser oracle characterization of $\mathrm{MIP}$](mip-equals-oracle-proof-systems.md)
- [Multilinear arithmetization of Oracle 3-SAT](arithmetization-of-oracle-3sat-via-multilinear-extension.md)
- [Soundness of the Babai-Fortnow-Lund multilinearity test](../../../../../InformationTheory/error-correcting-codes/local-testing-and-decoding/reed-muller-codes-and-local-decoding/soundness-of-the-multilinearity-test.md)

## Proof depends on

- [Upper bound $\mathrm{MIP} \subseteq \mathrm{NEXP}$](mip-contained-in-nexp.md)
- [Fortnow–Rompel–Sipser oracle characterization of $\mathrm{MIP}$](mip-equals-oracle-proof-systems.md)
- [Multilinear arithmetization of Oracle 3-SAT](arithmetization-of-oracle-3sat-via-multilinear-extension.md)
- [Soundness of the Babai-Fortnow-Lund multilinearity test](../../../../../InformationTheory/error-correcting-codes/local-testing-and-decoding/reed-muller-codes-and-local-decoding/soundness-of-the-multilinearity-test.md)

## Sources

- L. Babai, L. Fortnow, and C. Lund, "Non-deterministic exponential time has two-prover interactive protocols", *Computational Complexity* 1(1):3–40, 1991, Theorem 1.1, [https://doi.org/10.1007/BF01200056](https://doi.org/10.1007/BF01200056).
