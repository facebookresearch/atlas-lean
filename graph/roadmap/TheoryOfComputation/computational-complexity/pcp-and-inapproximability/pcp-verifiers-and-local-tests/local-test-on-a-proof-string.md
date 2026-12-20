# Local test on a proof string

A nonadaptive local test with proof positions $P$, alphabet $\Gamma$, seeds $R$ and query indices $Q$ consists of a map $q:R\times Q\to P$ and, for each seed $r$, a decision predicate $D_r:\Gamma^Q\to\{0,1\}$. Query positions may repeat.

## Expansion

The identities for passing, acceptance probability, query trace and seed information, and the BLR instance, are the task [Local test identities](local-test-wanted.md).

Statement prerequisites:

- [Blum–Luby–Rubinfeld linearity test](../property-testing-linearity-and-dictator-tests/blum-luby-rubinfeld-linearity-test/blr-test.md)

## Sources

- S. Arora and B. Barak, "Computational Complexity: A Modern Approach", Cambridge University Press, 2009.
- I. Dinur, "The PCP Theorem by Gap Amplification", Journal of the ACM 54(3), 2007.
