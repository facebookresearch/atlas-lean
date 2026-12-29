# Generalized Laguerre square integral with shifted weight

**Lemma (Teschl, §10.4, (10.68), p. 269).** Let $j$ and $k$ be nonnegative integers. Use the generalized Laguerre polynomial convention of (10.61), p. 268:

$$
L_j^{(k)}(x)=\sum_{i=0}^{j}(-1)^i\binom{j+k}{j-i}\frac{x^i}{i!}.
$$

Then its square integral with the weight $x^{k+1}e^{-x}$ is

$$
\int_0^\infty \bigl(L_j^{(k)}(x)\bigr)^2 x^{k+1}e^{-x}\,dx
=\frac{(j+k)!}{j!}(2j+k+1).
$$

## Depends on

- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=280), 2nd ed., AMS Graduate Studies in Mathematics 157, §10.4: (10.61), p. 268, gives the polynomial convention; (10.68), p. 269, states the integral; Problem 10.11, p. 271, asks for its proof.
