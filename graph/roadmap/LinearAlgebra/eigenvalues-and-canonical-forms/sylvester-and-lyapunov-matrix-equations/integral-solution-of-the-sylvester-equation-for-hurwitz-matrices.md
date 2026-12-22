# Integral solution of the Sylvester equation for Hurwitz matrices

Let $M$ and $N$ be real $n \times n$ [Hurwitz](../../special-matrices/nonnegative-matrices-and-perron-frobenius-theory/m-matrices-and-inverse-positive-matrices/m-matrices-and-hurwitz-stability/nonsingular-m-matrices/is-hurwitz.md) matrices: every complex eigenvalue of $M$ and every complex eigenvalue of $N$ has negative real part. Then the linear map $X \mapsto MX + XN$ of the space of real $n \times n$ matrices into itself is invertible. Moreover, for every real $n \times n$ matrix $Q$ the integral

$$P = -\int_0^\infty e^{tM} Q\, e^{tN}\, dt,$$

where $e^{tM}$ and $e^{tN}$ are [matrix exponentials](../../../Analysis/complex-analysis/differential-equations-in-the-complex-domain/matrix-exponential.md), converges absolutely, entry by entry, and $P$ is the unique real $n \times n$ matrix with $MP + PN = Q$.

## Depends on

- [Hurwitz matrix](../../special-matrices/nonnegative-matrices-and-perron-frobenius-theory/m-matrices-and-inverse-positive-matrices/m-matrices-and-hurwitz-stability/nonsingular-m-matrices/is-hurwitz.md)
- [Exponential of a complex square matrix](../../../Analysis/complex-analysis/differential-equations-in-the-complex-domain/matrix-exponential.md)

## Proof depends on

- [Exponential decay of a Hurwitz semigroup](../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/exists-norm-exp-smul-mul-vec-le.md)
- [Integrability of a decaying exponential on a half-line](../../../Analysis/real-functions/integration/evaluations-of-definite-and-improper-integrals/improper-integrals/integrability-of-a-decaying-exponential-on-a-half-line.md)
- [Monotonicity of the integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md)
- [Derivative of the exponential curve in a Banach algebra](../../../Analysis/ordinary-differential-equations/one-parameter-groups-of-matrices/derivative-of-the-exponential-curve-in-a-banach-algebra.md)
- [Derivative of a product of functions with values in a normed algebra](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)
- [Intertwining passes to the exponential](../../determinants-and-matrix-identities/matrix-exponential/exp-mul-eq-mul-exp-of-mul-eq.md)
- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Continuous linear maps commute with interval integrals](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/interval-integrals/continuous-linear-maps-commute-with-interval-integrals.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [A surjective endomorphism of a finite module is invertible](../../../RingTheory/modules/nakayama-and-finite-modules/surjective-endomorphism.md)

## Sources

- E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, 2nd ed., Texts in Applied Mathematics 6, Springer, 1998, <http://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf> (the author's copy), Section 5.7, Lemma 5.7.18 with its analytic proof, p. 230, stated there over $\mathbb K = \mathbb R$ or $\mathbb C$; Hurwitz matrices as in Definition C.5.2, p. 491.
