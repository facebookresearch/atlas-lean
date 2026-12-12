# Eigenvector comparison theorem for generalized Wigner matrices

Two generalized Wigner ensembles whose entry distributions agree in their first three off-diagonal and first two diagonal moments, and nearly agree in their fourth off-diagonal moments, have the same eigenvector projection statistics up to $N^{-\varepsilon}$, provided one of them satisfies the level repulsion estimate: uniformly for all indices, and at the energies of a set of indices for those indices alone.

Let $H^{\mathbf{v}} = (v_{ij})$ and $H^{\mathbf{w}} = (w_{ij})$ be generalized Wigner ensembles of the same size $N \ge 2$ and symmetry class, with orthonormal eigenbases $(\mathbf{u}^{\mathbf{v}}_j)$ and $(\mathbf{u}^{\mathbf{w}}_j)$, and write $\mathbb{E}^{\mathbf{v}}$ and $\mathbb{E}^{\mathbf{w}}$ for expectation under the two ensembles.

Say that the two ensembles **match to fourth order with error $N^{-2-a}$**, for a constant $a > 0$, when their entries have mean zero and

$$
\mathbb{E}^{\mathbf{v}}[h_{ij}^2] = \mathbb{E}^{\mathbf{w}}[h_{ij}^2] \quad (i \ne j), \qquad
\mathbb{E}^{\mathbf{v}}[h_{ij}^3] = \mathbb{E}^{\mathbf{w}}[h_{ij}^3] \quad (i \ne j), \qquad
\mathbb{E}^{\mathbf{v}}[h_{ii}^2] = \mathbb{E}^{\mathbf{w}}[h_{ii}^2],
$$

$$
\bigl|\mathbb{E}^{\mathbf{v}}[h_{ij}^4] - \mathbb{E}^{\mathbf{w}}[h_{ij}^4]\bigr| \le N^{-2-a} \quad (i \ne j),
$$

where $h_{ij}$ denotes the entry of whichever ensemble the expectation is taken under. So the first three off-diagonal moments and the first two diagonal moments agree exactly, and the fourth off-diagonal moments agree to within $N^{-2-a}$; in particular the two variance profiles coincide off the diagonal.

**Theorem (Bourgade–Yau, Theorem 5.2).** Suppose $H^{\mathbf{v}}$ satisfies the [level repulsion estimate](level-repulsion-estimate-for-generalized-wigner-matrices.md) uniformly and the two ensembles match to fourth order with error $N^{-2-a}$. Then there is an $\varepsilon > 0$, depending on $a$, such that for every integer $r \ge 1$, every deterministic unit vector $\mathbf{q} \in \mathbb{R}^N$ and all indices $j_1, \dots, j_r \in \llbracket 1, N\rrbracket$,

$$
\bigl(\mathbb{E}^{\mathbf{v}} - \mathbb{E}^{\mathbf{w}}\bigr)\,\Theta\bigl(N\langle \mathbf{q}, \mathbf{u}_{j_1}\rangle^2, \dots, N\langle \mathbf{q}, \mathbf{u}_{j_r}\rangle^2\bigr) = O(N^{-\varepsilon}),
$$

for every smooth $\Theta : \mathbb{R}^r \to \mathbb{R}$ whose partial derivatives of order $|m| \le 5$ satisfy $|\partial^m \Theta(x)| \le C(1 + |x|)^C$ for some constant $C$.

**The localized form the source uses.** Let $\mathcal{K} \subset \llbracket 1, N\rrbracket$ and suppose $H^{\mathbf{v}}$ satisfies the level repulsion estimate at every energy $E$ with $\gamma_k \le E \le \gamma_{k+1}$ for some $k \in \mathcal{K}$, rather than at every energy of the spectrum, the two ensembles matching to fourth order as above. Then the same conclusion holds for all indices $j_1, \dots, j_r \in \mathcal{K}$. This is the reading under which the source applies its theorem: having observed that the estimate was available near the edge and in the bulk but not in between, it assumes it on the index region $\mathbb{T}_N$ "needed for Theorem 1.2 and its corollaries", and draws its conclusions for indices in $\mathbb{T}_N$.

Three features distinguish this from comparison theorems for eigenvalues: the test function sees only eigenvectors, no eigenvalue enters it; the eigenvectors are projected on a fixed direction rather than read coordinatewise; and the indices range over the whole spectrum rather than the bulk. The level repulsion estimate is required of one ensemble only. The source obtains the theorem from Knowles and Yin's eigenvector comparison theorem, with the local semicircle law used there replaced by the isotropic local semicircle law, and records the resulting error bound, which Knowles and Yin's statement leaves implicit.

## Depends on

- [Generalized Wigner matrices and stochastic domination](../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)
- [Level repulsion estimate for generalized Wigner matrices](level-repulsion-estimate-for-generalized-wigner-matrices.md)
- [Classical semicircle eigenvalue quantiles](../local-laws-and-rigidity/classical-semicircle-eigenvalue-quantiles.md)

## Proof depends on

- [Green function comparison theorem for Wigner matrices](../dyson-bm-bulk-and-edge-universality/green-function-comparison-theorem.md)
- [Isotropic local semicircle law](../local-laws-and-rigidity/isotropic-local-semicircle-law.md)
- [Isotropic eigenvector delocalization for generalized Wigner matrices](isotropic-eigenvector-delocalization.md)

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, Comm. Math. Phys. 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6), Section 5, Theorem 5.2 and the five modifications of Knowles–Yin listed before it.
- A. Knowles and J. Yin, *Eigenvector distribution of Wigner matrices*, Probab. Theory Related Fields 155 (2013), no. 3–4, 543–582, [DOI](https://doi.org/10.1007/s00440-011-0407-y), Theorem 1.10, the comparison theorem this extends.
- L. Erdős, H.-T. Yau and J. Yin, *Bulk universality for generalized Wigner matrices*, Probab. Theory Related Fields 154 (2012), no. 1–2, 341–407, [DOI](https://doi.org/10.1007/s00440-011-0390-3), Theorem 2.3, the Green function comparison theorem the argument runs on.
