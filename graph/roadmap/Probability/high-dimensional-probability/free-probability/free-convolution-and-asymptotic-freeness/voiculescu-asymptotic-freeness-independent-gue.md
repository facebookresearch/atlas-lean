# Voiculescu's asymptotic freeness of independent GUE matrices

Independent $N \times N$ GUE matrices $X_N^{(1)}, \dots, X_N^{(m)}$ and deterministic matrices $D_N^{(1)}, \dots, D_N^{(r)}$ with converging joint $*$-distribution are almost surely asymptotically free as $N \to \infty$, with free semicircular limits.

Fix integers $m \ge 1$ and $r \ge 0$. For each $N \ge 1$, let $X_N^{(1)}, \dots, X_N^{(m)}$ be independent $N \times N$ normalized GUE random matrices, and let $D_N^{(1)}, \dots, D_N^{(r)}$ be deterministic $N \times N$ complex matrices with uniformly bounded operator norms $\sup_N \|D_N^{(j)}\|_{\mathrm{op}} < \infty$ whose joint $*$-moments under the normalized trace $\operatorname{tr}_N = N^{-1}\operatorname{Tr}$ converge as $N \to \infty$ to those of elements $d_1, \dots, d_r$ in a $C^*$-probability space $(A, \varphi)$. Then almost surely, for every noncommutative polynomial $P$ in $m + 2r$ indeterminates,

$$
\lim_{N \to \infty} \operatorname{tr}_N\Bigl(P\bigl(X_N^{(1)}, \dots, X_N^{(m)}, D_N^{(1)}, (D_N^{(1)})^*, \dots, D_N^{(r)}, (D_N^{(r)})^*\bigr)\Bigr) = \varphi\Bigl(P\bigl(s_1, \dots, s_m, d_1, d_1^*, \dots, d_r, d_r^*\bigr)\Bigr),
$$

where $s_1, \dots, s_m$ are standard semicircular elements such that $\{s_1\}, \dots, \{s_m\}, \{d_1, \dots, d_r\}$ are freely independent in $(A, \varphi)$.

## Depends on

- [Free independence](../is-freely-independent.md)
- [Wigner's semicircle law](../../random-matrices/wigner-s-semicircle-law/wigner-semicircle.md)
- [The free central limit theorem](../free-central-limit.md)
- [$C^*$-probability space](c-star-probability-space-and-analytic-r-transform.md)
- [Spectral distribution of a self-adjoint element](spectral-distribution-of-a-self-adjoint-element.md)

## Proof depends on

- [Free independence](../is-freely-independent.md)
- [Wigner's semicircle law](../../random-matrices/wigner-s-semicircle-law/wigner-semicircle.md)
- [The free cumulants of the semicircle law](../free-cumulant-semicircle.md)
- [Concentration of linear spectral statistics](../../random-matrices/wigner-s-semicircle-law/concentration-trace-lipschitz.md)
- [$C^*$-probability space](c-star-probability-space-and-analytic-r-transform.md)
- [Spectral distribution of a self-adjoint element](spectral-distribution-of-a-self-adjoint-element.md)

## Sources

- D. Voiculescu, *Limit laws for random matrices and free products*, Invent. Math. 104 (1991), 201–220, Theorem 2.2, [Springer](https://doi.org/10.1007/BF01245072).
- G. W. Anderson, A. Guionnet, and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge Studies in Advanced Mathematics 118, Cambridge University Press (2010), [Cambridge University Press](https://doi.org/10.1017/CBO9780511801334), Chapter 5, Section 5.4, Theorem 5.4.2 and Theorem 5.4.5.
- J. A. Mingo and R. Speicher, *Free Probability and Random Matrices*, Fields Institute Monographs 35, Springer (2017), [Springer](https://link.springer.com/book/10.1007/978-1-4939-6942-5), Chapter 4, Theorem 4.1.6.
