# Moran's equality for affine-symmetric iterated function systems

Let $d$ and $n$ be natural numbers and let
$(f_i)_{i < n}$ be an affine-symmetric iterated function system on $\mathbb{R}^d$ with common
contraction factor $\lambda \in (0,1)$ that satisfies the open set condition. An attractor
$S \subseteq \mathbb{R}^d$ is a nonempty compact set with $S = \bigcup_{i < n} f_i(S)$. Since the
union is empty when $n = 0$, no attractor exists in that case. Thus an attractor forces $n \ge 1$,
so $\log n$ is defined and the Hausdorff dimension is

$$\dim_H S = -\frac{\log n}{\log \lambda}.$$

## Sources

- P. A. P. Moran, *Additive functions of intervals and Hausdorff measure*, Proc. Cambridge Philos. Soc. 42 (1946); J. E. Hutchinson, *Fractals and self similarity*, Indiana Univ. Math. J. 30 (1981). Knill, *Some fundamental theorems in mathematics*, §105. Problem `moran_equality_affine` of the lean-eval benchmark.
