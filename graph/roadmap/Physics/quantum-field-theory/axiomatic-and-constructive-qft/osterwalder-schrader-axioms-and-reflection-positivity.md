# Osterwalder–Schrader axioms and reflection positivity

The Osterwalder–Schrader axioms specify Euclidean Schwinger functions via Euclidean invariance, permutation symmetry, clustering, a linear growth bound, and reflection positivity across the $x^0 = 0$ hyperplane.

Work on $d$-dimensional Euclidean space $\mathbb{R}^d$ ($d \ge 2$) with coordinates $x = (x^0, \mathbf{x}) \in \mathbb{R} \times \mathbb{R}^{d-1}$, time reflection $\theta(x^0, \mathbf{x}) = (-x^0, \mathbf{x})$, and positive-time Schwartz subspace

$$
\mathcal{S}_+(\mathbb{R}^{nd}) = \left\{ f \in \mathcal{S}(\mathbb{R}^{nd}) : \operatorname{supp}(f) \subseteq \{0 < x_1^0 < x_2^0 < \dots < x_n^0\} \right\}.
$$

Write $\mathbb{R}^{nd}_{\ne}$ for the open subset of $n$-tuples of pairwise distinct points in $\mathbb{R}^d$, and define the reflection-adjoint action $(\Theta f)(x_1, \dots, x_n)$ to be $\overline{f(\theta x_n, \dots, \theta x_1)}$.

A sequence of distributions $\{S_n \in \mathcal{S}'(\mathbb{R}^{nd}_{\ne})\}_{n \ge 0}$ ($S_0 = 1$) satisfies the **Osterwalder–Schrader axioms** (OS0'–OS4) for a scalar Euclidean field theory if:

1. **OS0' (Temperedness and linear growth condition):** Each $S_n$ is a tempered distribution on $\mathbb{R}^{nd}_{\ne}$ satisfying the Osterwalder–Schrader (1975) factorial growth bound $|S_n(f)| \le \sigma (n!)^\beta |f|_{s \cdot n}$ for fixed constants $\sigma, \beta > 0$ and a sequence of Schwartz seminorms whose order grows at most linearly in $n$ (in Glimm–Jaffe's generating-functional formulation, analyticity OS0 together with regularity OS1 plays this role, while their OS2, OS3, and OS4 denote invariance, reflection positivity, and ergodicity respectively).
2. **OS1 (Euclidean invariance):** Each $S_n$ is invariant under the full Euclidean group $\mathrm{E}(d) = \mathbb{R}^d \rtimes \mathrm{O}(d)$.
3. **OS2 (Reflection positivity):** For every terminating sequence $(f_0, f_1, \dots, f_N)$ with $f_n \in \mathcal{S}_+(\mathbb{R}^{nd})$,

$$
\sum_{m, n = 0}^N S_{m + n}(\Theta f_m \otimes f_n) \ge 0.
$$

4. **OS3 (Symmetry):** $S_n(x_{\pi(1)}, \dots, x_{\pi(n)}) = S_n(x_1, \dots, x_n)$ for every permutation $\pi \in S_n$.
5. **OS4 (Cluster property):** For every spatial translation vector $a = (0, \mathbf{a}) \ne 0$, $S_{m+n}(f \otimes T_{\lambda a} g) \to S_m(f) S_n(g)$ as $\lambda \to \infty$.

## Depends on

- [Wightman distributions and the reconstruction theorem](wightman-distributions-and-reconstruction-theorem.md)

## Proof depends on

None.

## Sources

- K. Osterwalder and R. Schrader, "Axioms for Euclidean Green's functions", *Communications in Mathematical Physics* 31 (1973), 83–112. https://doi.org/10.1007/BF01645738, §2 (original Euclidean axioms E0–E4 and reflection positivity).
- K. Osterwalder and R. Schrader, "Axioms for Euclidean Green's functions II", *Communications in Mathematical Physics* 42 (1975), 281–305. https://doi.org/10.1007/BF01608978, §2 and §5 (the linear growth condition E0' required for the reconstruction theorem).
- J. Glimm and A. Jaffe, *Quantum Physics: A Functional Integral Point of View*, 2nd ed., Springer, 1987. https://doi.org/10.1007/978-1-4612-4728-9, Chapter 6, §6.1 (Osterwalder–Schrader axioms in measure-theoretic generating-functional form).
