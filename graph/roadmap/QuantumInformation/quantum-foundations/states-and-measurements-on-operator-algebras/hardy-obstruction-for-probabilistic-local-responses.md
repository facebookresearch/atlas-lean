# Hardy obstruction for probabilistic local responses

Every local behaviour that satisfies Hardy's conditions has Hardy probability zero.

Let $P$ be a local behaviour with two binary settings and two binary outcomes per party, in the sense of [Hardy's conditions and the Hardy probability](hardy-conditions.md). For all $a,b,x,y\in\{0,1\}$ the same probability space $(\Lambda,\mu)$ and measurable local response distributions give

$$P(a,b\mid x,y)=\int_\Lambda p_A(a\mid x,\lambda)\,p_B(b\mid y,\lambda)\,d\mu(\lambda).$$

Then

$$P(1,1\mid 0,0)\le P(1,0\mid 0,1)+P(0,1\mid 1,0)+P(1,1\mid 1,1).$$

In particular, if

$$P(1,0\mid 0,1)=0,\qquad P(0,1\mid 1,0)=0,\qquad P(1,1\mid 1,1)=0,$$

then $P(1,1\mid 0,0)=0$.

Some finite-dimensional quantum behaviours satisfy the same three conditions with a positive Hardy probability: see [the largest Hardy probability for two qubits](two-qubit-hardy-maximum.md). The contradiction with local models is reached through probabilities that vanish and one that does not, not through an inequality between averages, hence the name *nonlocality without inequalities*.

## Depends on

- [Hardy's conditions and the Hardy probability](hardy-conditions.md)

## Proof depends on

- [Deterministic cover of the Hardy event](deterministic-cover-of-the-hardy-event.md)
- [Monotonicity of the integral of integrable functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md)
- [Additivity of the integral of integrable functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)

## Expansion

Distinguish the inequality for the four response distributions at a fixed hidden variable from the inequality for the behaviour averaged over the hidden variable.

## Sources

- The main result is derived here.
- L. Hardy, "Quantum mechanics, local realistic theories, and Lorentz-invariant realistic theories", Physical Review Letters 68 (1992), 2981–2984, https://doi.org/10.1103/PhysRevLett.68.2981 (not read; unverified).
- L. Hardy, "Nonlocality for two particles without inequalities for almost all entangled states", Physical Review Letters 71 (1993), 1665–1668, https://doi.org/10.1103/PhysRevLett.71.1665 (not read; unverified).
