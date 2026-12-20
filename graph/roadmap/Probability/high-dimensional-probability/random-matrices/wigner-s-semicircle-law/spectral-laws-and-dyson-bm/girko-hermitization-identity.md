# Girko's Hermitization identity

The logarithmic potential of the empirical eigenvalue measure of a square complex matrix $A$ is determined by the empirical singular-value measures of the shifted matrices $A - zI$.

For any $N \times N$ complex matrix $A$ with $N \ge 1$, with empirical eigenvalue measure $\mu_A = N^{-1} \sum_{j=1}^N \delta_{\lambda_j(A)}$, the eigenvalues taken with algebraic multiplicity, and empirical singular-value measure $\nu_{A - zI} = N^{-1} \sum_{j=1}^N \delta_{s_j(A - zI)}$, for every $z \in \mathbb{C}$ with $\det(A - zI) \ne 0$ (that is, $z$ not in the spectrum of $A$),

$$
U_{\mu_A}(z) = -\frac{1}{N} \log |\det(A - zI)| = -\int_0^\infty \log x\, d\nu_{A - zI}(x).
$$

Here the integral is taken over the whole line, which equals the integral over $[0,\infty)$ since $\nu_{A - zI}$ is supported there.

## Expansion

Statement prerequisites:

- [Empirical spectral measure of a Hermitian matrix](../empirical-spectral-measure-herm.md)
- [Logarithmic potential of a planar probability measure](logarithmic-potential-and-girko-hermitization.md)

Proof prerequisites:

- [Empirical spectral measure of a Hermitian matrix](../empirical-spectral-measure-herm.md)
- [Logarithmic potential of a planar probability measure](logarithmic-potential-and-girko-hermitization.md)

## Sources

- T. Tao, *Topics in Random Matrix Theory*, Graduate Studies in Mathematics 132, American Mathematical Society (2012), [AMS](https://doi.org/10.1090/gsm/132), Chapter 2, Section 2.8, Lemma 2.8.1.
- C. Bordenave and D. Chafaï, *Around the circular law*, Probab. Surv. 9 (2012), 1–89, [Project Euclid](https://doi.org/10.1214/11-PS183), Section 4.1, Equation (4.7), and Lemma 4.3.
