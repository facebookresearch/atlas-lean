# Integral solution of the Sylvester equation for Hurwitz matrices

Let $M$ and $N$ be real $n \times n$ [Hurwitz](../../special-matrices/nonnegative-matrices-and-perron-frobenius-theory/m-matrices-and-inverse-positive-matrices/m-matrices-and-hurwitz-stability/nonsingular-m-matrices/is-hurwitz.md) matrices: every complex eigenvalue of $M$ and every complex eigenvalue of $N$ has negative real part. Then the linear map $X \mapsto MX + XN$ of the space of real $n \times n$ matrices into itself is invertible. Moreover, for every real $n \times n$ matrix $Q$ the integral

$$P = -\int_0^\infty e^{tM} Q\, e^{tN}\, dt,$$

where $e^{tM}$ and $e^{tN}$ are [matrix exponentials](../../../Analysis/complex-analysis/differential-equations-in-the-complex-domain/matrix-exponential.md), converges absolutely, entry by entry, and $P$ is the unique real $n \times n$ matrix with $MP + PN = Q$.

## Sources

- E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, 2nd ed., Texts in Applied Mathematics 6, Springer, 1998, <http://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf> (the author's copy), Section 5.7, Lemma 5.7.18 with its analytic proof, p. 230, stated there over $\mathbb K = \mathbb R$ or $\mathbb C$; Hurwitz matrices as in Definition C.5.2, p. 491.
