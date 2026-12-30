# Least squared distance through a semidefinite constraint

Let $I$ be a finite set, $T\subseteq\mathbb R^I$ any set, $p\in\mathbb R^I$ and $t\in\mathbb R$. For $y\in\mathbb R^I$ and $u\in\mathbb R$, consider the [symmetric real matrix](distance-pencil.md)

$$
D(y,u)=\begin{pmatrix}u&y^{\top}\\ y&1_I\end{pmatrix},
$$

where $1_I$ is the identity matrix. Then $t$ is the minimum of $\sum_{i\in I}(v_i-p_i)^2$ over $v\in T$ if and only if $t$ is the minimum of the real numbers $u$ for which some $v\in T$ makes $D(v-p,u)$ positive semidefinite.

Neither minimum is assumed to exist: each side says that its minimum exists and equals $t$. If $T$ is a linear image of a spectrahedron, as each [sparse moment cone](sparse-moment-cones-as-linear-images.md) is, the second problem is a semidefinite program.

## Sources

- Z. Rosen, G. Scholten, C. Vinzant, "Sparse moments of univariate step functions and allele frequency spectra", arXiv:2012.14467 (2020), §4, <https://doi.org/10.48550/arXiv.2012.14467>; published in *Vietnam Journal of Mathematics* 50(2) (2022) 523–544, <https://doi.org/10.1007/s10013-022-00548-5>. Locators follow arXiv v1.
