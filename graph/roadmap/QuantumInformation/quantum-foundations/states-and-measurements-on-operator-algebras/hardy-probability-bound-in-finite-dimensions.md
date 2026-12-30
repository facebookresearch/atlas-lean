# Device-independent bound on the Hardy probability

In every finite dimension, with any state and any measurements, the Hardy probability compatible with Hardy's conditions is at most $(5\sqrt 5 - 11)/2$.

**Theorem (Rabelo, Zhi and Scarani).** Let $P$ be a finite-dimensional quantum behaviour, in the sense of [Hardy's conditions and the Hardy probability](hardy-conditions.md): any finite-dimensional Hilbert spaces $H_A$ and $H_B$, any density operator on $H_A \otimes H_B$ and any two-outcome measurements given by positive operators. If $P$ satisfies Hardy's conditions, then

$$P(1, 1 \mid 0, 0) \le \frac{5\sqrt 5 - 11}{2}.$$

The bound is attained already by two qubits: [the largest Hardy probability for two qubits](two-qubit-hardy-maximum.md).

## Expansion

A good expansion first checks the statement, for any density operator and any two-outcome measurements given by positive operators, against Theorem 1 and its proof in the source below. It then adds pages for:

- the Naimark dilation of a two-outcome measurement on a finite-dimensional space to a projective measurement on a larger finite-dimensional space, with the same outcome probabilities for every state;
- Jordan's lemma: for two orthogonal projections on a finite-dimensional complex Hilbert space, the space is an orthogonal sum of subspaces of dimension at most $2$, each invariant under both projections.

With them, the proof reduces to [the two-qubit maximum](two-qubit-hardy-maximum.md).

## Depends on

- [Hardy's conditions and the Hardy probability](hardy-conditions.md)

## Proof depends on

- [The largest Hardy probability for two qubits is (5√5 − 11)/2](two-qubit-hardy-maximum.md)

## Sources

- R. Rabelo, L. Y. Zhi and V. Scarani, "Device-independent bounds for Hardy's experiment", Physical Review Letters 109 (2012), 180401, https://doi.org/10.1103/PhysRevLett.109.180401; arXiv:1205.3280v2, Theorem 1 and its proof (not read; unverified).
