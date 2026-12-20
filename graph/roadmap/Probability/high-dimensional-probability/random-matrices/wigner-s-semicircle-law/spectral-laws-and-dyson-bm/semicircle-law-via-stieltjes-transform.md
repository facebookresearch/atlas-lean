# Wigner's semicircle law via the Stieltjes transform and Schur complement

For a Wigner matrix, the Stieltjes transform of the empirical eigenvalue measure converges in probability to that of the semicircle law, which solves a quadratic equation; hence the empirical measure converges weakly in probability to the semicircle law.

Let $\{Z_{i,j}\}_{1 \le i < j}$ and $\{Y_i\}_{1 \le i}$ be two independent families of i.i.d. zero-mean real random variables with $\mathbb{E} Z_{1,2}^2 = 1$ and $r_k := \max(\mathbb{E}|Z_{1,2}|^k, \mathbb{E}|Y_1|^k) < \infty$ for all integers $k \ge 1$, and let $X_N$ be the symmetric $N \times N$ Wigner matrix with $X_N(i, j) = X_N(j, i) = Z_{i,j}/\sqrt{N}$ for $i < j$ and $X_N(i, i) = Y_i/\sqrt{N}$. Let $L_N$ be the empirical measure of the eigenvalues of $X_N$, with Stieltjes transform $S_{L_N}(z) = N^{-1} \operatorname{tr}((X_N - zI)^{-1})$. Then for every $z \in \mathbb{C} \setminus \mathbb{R}$, $S_{L_N}(z)$ converges in probability to $s(z)$, the solution of

$$
s(z)\bigl(z + s(z)\bigr) + 1 = 0, \qquad s(z) = -\frac{1}{2}\Bigl(z - \sqrt{z^2 - 4}\Bigr),
$$

with the branch of the square root for which $\Im s(z)$ has the sign of $\Im z$; $s$ is the Stieltjes transform of the semicircle distribution $\sigma$. Consequently, $L_N \to \sigma$ weakly, in probability.

## Depends on

- [Empirical spectral measure of a Hermitian matrix](../empirical-spectral-measure-herm.md)
- [Semicircle distribution defined by its density](../semicircle-real.md)
- [Stieltjes transform of a probability measure](stieltjes-transform-and-inversion.md)

## Proof depends on

- [Empirical spectral measure of a Hermitian matrix](../empirical-spectral-measure-herm.md)
- [Semicircle distribution defined by its density](../semicircle-real.md)
- [Concentration of linear spectral statistics](../concentration-trace-lipschitz.md)
- [Stieltjes transform of a probability measure](stieltjes-transform-and-inversion.md)
- [Stieltjes inversion formula](stieltjes-perron-inversion-and-weak-convergence.md)
- [Stieltjes transforms and weak convergence](stieltjes-transform-weak-convergence-criterion.md)

## Sources

- G. W. Anderson, A. Guionnet, and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge Studies in Advanced Mathematics 118, Cambridge University Press (2010), [Cambridge University Press](https://doi.org/10.1017/CBO9780511801334), Chapter 2, Section 2.1, (2.1.1)–(2.1.2) and Theorem 2.1.1, and Section 2.4, (2.4.6)–(2.4.7) and Proof #3 of Theorem 2.1.1 (Subsection 2.4.2).
