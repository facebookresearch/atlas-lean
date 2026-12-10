# Circulant matrices are diagonalized by the Fourier matrix

Let $n \ge 1$, let $v : \mathbb{Z}/n\mathbb{Z} \to \mathbb{C}$, and let $C(v)$ be the circulant
matrix whose entry in row $k$ and column $l$ is $v(k - l)$. Then

$$C(v)\, F_n = F_n \operatorname{diag}\bigl(\lambda_j(v)\bigr)_{j \in \mathbb{Z}/n\mathbb{Z}},$$

where $F_n$ is the [Fourier matrix](../the-fourier-matrix/fourier-matrix.md) and
$\lambda_j(v) = \sum_k v(k)\, \zeta_n^{-kj}$ are the [Fourier eigenvalues](circulant-eigenvalue.md),
$\zeta_n = e^{2\pi i/n}$. Since $F_n$ is invertible, every circulant matrix is diagonalized by the
Fourier matrix.

## Remarks

The source's claims beyond the statement above. [Varignon’s theorem](../../../../Geometry/polygon-geometry/polygons/varignon.md).

## Sources

- Frédéric Paulin, *Cours d’agrégation : algèbre et géométrie euclidienne et hermitienne*, 2025–2026, [Exercise E.7(1), p. 32](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_Agregation.pdf#page=32) and [solution, p. 61](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_Agregation.pdf#page=61), for the Fourier diagonalisation of a circulant. Paulin specifies the first row instead of the first column used above.
