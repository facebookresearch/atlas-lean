# Free additive convolution as the limit of randomly rotated sums

For uniformly bounded real diagonal matrices $D_N^{(1)}, D_N^{(2)}$ whose diagonal entries have limit distributions $\mu_1, \mu_2$, and a Haar-distributed unitary $U_N$, the empirical spectral measure of $D_N^{(1)} + U_N D_N^{(2)} U_N^*$ converges almost surely to $\mu_1 \boxplus \mu_2$.

For each $N \ge 1$, let $D_N^{(1)}$ and $D_N^{(2)}$ be deterministic real diagonal $N \times N$ matrices with $\sup_N \max\bigl(\|D_N^{(1)}\|, \|D_N^{(2)}\|\bigr) \le C$ for a constant $C$, such that for $j = 1, 2$ the empirical measure $\frac{1}{N} \sum_{k = 1}^{N} \delta_{(D_N^{(j)})_{kk}}$ of the diagonal entries of $D_N^{(j)}$ converges weakly as $N \to \infty$ to a probability measure $\mu_j$ on $\mathbb{R}$, which is then supported in $[-C, C]$. Let $U_N$ be a random matrix distributed according to the normalized [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md) of the unitary group $U(N)$. Then almost surely the [empirical spectral measure](../../random-matrices/wigner-s-semicircle-law/empirical-spectral-measure-herm.md) of the Hermitian matrix $D_N^{(1)} + U_N D_N^{(2)} U_N^*$ converges weakly, as $N \to \infty$, to the [free additive convolution](free-additive-convolution-and-r-transform-additivity.md) $\mu_1 \boxplus \mu_2$.

## Depends on

- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md)
- [Empirical spectral measure of a Hermitian matrix](../../random-matrices/wigner-s-semicircle-law/empirical-spectral-measure-herm.md)
- [Free additive convolution and additivity of the analytic $R$-transform](free-additive-convolution-and-r-transform-additivity.md)

## Proof depends on

- [Almost sure asymptotic freeness of Haar-distributed unitary and deterministic matrices](almost-sure-asymptotic-freeness-haar-unitary.md)
- [Free additive convolution and additivity of the analytic $R$-transform](free-additive-convolution-and-r-transform-additivity.md)
- [Spectral distribution of a self-adjoint element](spectral-distribution-of-a-self-adjoint-element.md)
- [Empirical spectral measure of a Hermitian matrix](../../random-matrices/wigner-s-semicircle-law/empirical-spectral-measure-herm.md)

## Sources

- G. W. Anderson, A. Guionnet, and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge Studies in Advanced Mathematics 118, Cambridge University Press (2010), [Cambridge University Press](https://doi.org/10.1017/CBO9780511801334), read in the authors' copy, Chapter 5, §5.4, Corollary 5.4.11 (ii), p. 391, and its proof from Theorem 5.4.10, pp. 394–395.
