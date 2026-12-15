# Bleher–Sinai and Collet–Eckmann hierarchical RG fixed-point theorem

For Dyson's hierarchical RG recursion $\mathcal{R}_c$, the Gaussian fixed point is stable for $\sqrt{2} < c < 2$ ($d > 4$), while for $c = \sqrt{2} - \varepsilon$ ($\varepsilon > 0$ small, $d = 4 - O(\varepsilon)$) a nontrivial non-Gaussian fixed point bifurcates with rigorous non-mean-field critical scaling.

Consider the Dyson hierarchical renormalization-group operator $\mathcal{R}_c$ on even, rapidly decaying probability densities on $\mathbb{R}$, parameterized by $c \in (1, 2)$ (effective dimension $d = 2 / (1 - \log_2 c)$, so $c > \sqrt{2} \iff d > 4$ and $c < \sqrt{2} \iff d < 4$).

**Theorem (Bleher–Sinai, 1973–1975; Collet–Eckmann, 1978).**

1. (Gaussian fixed point for all $c \in (1, 2)$.) For every $c \in (1, 2)$ and $\beta > 0$, the centered Gaussian density $g^*(x) = \sqrt{a_0 / \pi}\, e^{-a_0 x^2}$ with $a_0 = \beta c / (2(2 - c))$ is a fixed point of $\mathcal{R}_c$. Its linearized operator $D\mathcal{R}_c(g^*)$ on even Hermite polynomials $H_{2k}$ (orthogonal with respect to the Gaussian weight of variance $v = c / (4 a_0 (c - 1))$) has exact eigenvalues

$$
\lambda_{2k}(c) = 2\, c^{-k}
\qquad (k = 1, 2, 3, \dots).
$$

2. (Mean-field Gaussian regime, $\sqrt{2} < c < 2$, i.e. $d > 4$.) Here $\lambda_2 = 2/c > 1$ is the unique expanding even eigenvalue while $\lambda_4 = 2/c^2 < 1$ is strictly contracting. For asymptotically hierarchical models whose block-spin densities at some level $n_0$ are sufficiently close to $g^*$ (Bleher–Sinai's Condition 2, which defines a nonempty open set of models), there is exactly one critical inverse temperature $\beta_{cr}$ in the given interval; at $\beta_{cr}$ the normalized block-spin sum converges to a Gaussian law with non-standard normalization, and near $\beta_{cr}$ the susceptibility, correlation functions and spontaneous magnetization have the mean-field (Landau) exponents.

3. (Nontrivial Wilson–Fisher-type fixed point, $c = \sqrt{2} - \varepsilon$ with $\varepsilon > 0$ small, i.e. $d = 4 - O(\varepsilon) < 4$.) At $c = \sqrt{2}$, $\lambda_4 = 1$ crosses marginality and becomes relevant ($\lambda_4 > 1$) for $c < \sqrt{2}$. For sufficiently small $\varepsilon > 0$, there exists a nontrivial non-Gaussian fixed point $f^*_\varepsilon = \mathcal{R}_{\sqrt{2}-\varepsilon}(f^*_\varepsilon)$ bifurcating from $g^*$ with a single expanding even eigenvalue $\lambda_2(\varepsilon) > 1$ and strictly contracting spectrum on the codimension-one critical manifold. This branch is thermodynamically stable: for every asymptotically hierarchical model in a nonempty open set of initial distributions (Bleher–Sinai 1975, condition (U) of §8) there is exactly one $\beta_{cr}$, at which the rescaled block-spin densities converge to $f^*_\varepsilon$, with non-mean-field critical indices.

## Depends on

- [Dyson's hierarchical spin model and exact block-spin recursion](dyson-hierarchical-spin-model.md): Dyson hierarchical spin model and exact recursion $\mathcal{R}_c$
- [Linearized RG operator, scaling dimensions, and Widom scaling](linearized-rg-and-scaling-dimensions.md): linearized RG spectrum and relevant/irrelevant classification

## Proof depends on

- [Dyson's hierarchical spin model and exact block-spin recursion](dyson-hierarchical-spin-model.md): action of $\mathcal{R}_c$ on Gaussian and Hermite-polynomial perturbations
- [Linearized RG operator, scaling dimensions, and Widom scaling](linearized-rg-and-scaling-dimensions.md): stable-manifold and bifurcation analysis around $g^*$
- [Gaussian solution of the main integral equation of hierarchical models](hierarchical-gaussian-solution.md): the Gaussian fixed point of item 1
- [Bleher–Sinai critical point with a Gaussian limit for asymptotically hierarchical models](bleher-sinai-gaussian-critical-point.md): the critical point and the Gaussian limit in item 2, for Dyson's form
- [Bleher–Sinai non-Gaussian solutions of the hierarchical equation](bleher-sinai-non-gaussian-hierarchical-fixed-points.md): the non-Gaussian fixed point in item 3, for Dyson's form

## Expansion

Break into what the pages above leave: (1) the passage from the recursion $\mathcal{R}_c$ of Dyson's model to Bleher and Sinai's main integral equation with $r = 2$, $g = c/2$ and $h = 0$, for which their $a_0(\beta) = (g + h)\beta/(r - c)$ is the $a_0 = \beta c / (2(2 - c))$ above, and from their form $c((t_1 + t_2)/2)^2$ to this one; (2) the spectrum of item 1, the eigenvalues $2c^{-k}$ with Hermite eigenvectors of the linearization at the Gaussian solution in the weighted space $L^2_{ev}(\mathbb R; e^{-\gamma z^2})$ (Bleher–Sinai 1975, §2, and 1973, §2, which state it citing Bateman and Erdélyi, *Higher transcendental functions*, Vol. II); (3) the mean-field critical behaviour of item 2 away from $\beta_{cr}$ (Bleher–Sinai 1973, Theorems 2 and 3 and Corollary 2; the source states them without proof and says that these cases "were considered by the first author"); (4) the hyperbolicity of the linearization at $f^*_\varepsilon$ claimed in item 3 (Bleher–Sinai 1975, Theorem 3.1, applied at the non-Gaussian solution, and the count of unstable eigenspaces in §2); (5) the thermodynamic stability of the branch $k = 1$ and its non-mean-field indices in item 3 (Bleher–Sinai 1975, §8, Theorems 8.1–8.5, whose proofs the source omits as following "the same way as the proof of the basic theorem" and the technique of Bleher's earlier paper).

## Sources

- P. M. Bleher and Ya. G. Sinai, "Investigation of the critical point in models of the type of Dyson's hierarchical models", *Communications in Mathematical Physics* 33 (1973), 23–42, [doi:10.1007/BF01645604](https://doi.org/10.1007/BF01645604); "Critical indices for Dyson's asymptotically-hierarchical models", 45 (1975), 247–278, [doi:10.1007/BF01608331](https://doi.org/10.1007/BF01608331). 1973: §2 (Gaussian fixed point and the spectrum of its linearization, Conditions 1–2, Theorems 1–3, pp. 25–29); 1975: §1, Eq. (1.3) and Theorem 1 (pp. 248–249), §2 (eigenvalues $2c^{-k}$ with Hermite eigenvectors, critical values $c_k = 2^{1/(k+1)}$, p. 250), Theorem 3.1 (pp. 251–252) and §8, Theorems 8.1–8.5 (pp. 269–271).
- P. Collet and J.-P. Eckmann, *A Renormalization Group Analysis of the Hierarchical Model in Statistical Mechanics*, Lecture Notes in Physics 74, Springer, 1978.
