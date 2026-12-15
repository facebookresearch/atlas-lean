# Eigenvector comparison theorem for generalized Wigner matrices

Two real generalized Wigner ensembles whose entry distributions agree in their first three off-diagonal and first two diagonal moments, and nearly agree in their fourth off-diagonal moments, have the same eigenvector projection statistics up to $N^{-\varepsilon}$, provided one of them satisfies the level repulsion estimate uniformly.

Let $H^{\mathbf{v}} = (v_{ij})$ and $H^{\mathbf{w}} = (w_{ij})$ be real symmetric generalized Wigner ensembles of the same size $N \ge 2$, with orthonormal eigenbases $(\mathbf{u}^{\mathbf{v}}_j)$ and $(\mathbf{u}^{\mathbf{w}}_j)$, and write $\mathbb{E}^{\mathbf{v}}$ and $\mathbb{E}^{\mathbf{w}}$ for expectation under the two ensembles.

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

The statement is the real symmetric one: the moments compared are plain powers of the entries, and the arguments of $\Theta$ are the squares $\langle \mathbf{q}, \mathbf{u}_j\rangle^2$ rather than $|\langle \mathbf{q}, \mathbf{u}_j\rangle|^2$. Three features distinguish it from Knowles–Yin's Theorem 1.10: the test function sees only eigenvectors, no eigenvalue enters it; the eigenvectors are projected on a fixed direction rather than read coordinatewise; and the indices range over the whole spectrum rather than the bulk. The level repulsion estimate is required of one ensemble only.

## Remarks

The source's claims beyond the statement above. It describes the theorem as "a slight extension of [22, Theorem 1.10] with the following modifications: (1) We slightly weaken the fourth moment matching condition. (2) The original theorem was only for components of eigenvectors; we allow the eigenvector to project to a fixed direction. (3) We state it for all energies in the entire spectrum. (4) We include an error bound for the comparison. (5) We state it only for eigenvectors with no involvement of eigenvalues." Of its proof it says: "Theorem 5.2 can be proved using the argument in [22]; the only modification is to replace the local semicircle law used in [22] by the isotropic local semicircle law", and adds: "Notice that near the edge, the four moment matching condition can be replaced by just two moments." Here [22] is Knowles–Yin, listed below.

Of the Hermitian case, the source says, at the opening of the section where it proves the relaxation this theorem is applied to: "From now on we only consider the symmetric ensemble. The Hermitian case can be treated with the same arguments and only notational changes."

## Depends on

- [Generalized Wigner matrices and stochastic domination](../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)
- [Level repulsion estimate for generalized Wigner matrices](level-repulsion-estimate-for-generalized-wigner-matrices.md)

## Proof depends on

- [Green function comparison theorem for Wigner matrices](../dyson-bm-bulk-and-edge-universality/green-function-comparison-theorem.md)
- [Isotropic local semicircle law](../local-laws-and-rigidity/isotropic-local-semicircle-law.md)
- [Isotropic eigenvector delocalization for generalized Wigner matrices](isotropic-eigenvector-delocalization.md)

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, Comm. Math. Phys. 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6); read in the preprint [arXiv:1312.1301v6](https://arxiv.org/abs/1312.1301), whose numbering the locators below use: Section 5, Theorem 5.2 with the five modifications of Knowles–Yin listed before it, and Section 4's opening sentence on the Hermitian case.
- A. Knowles and J. Yin, *Eigenvector distribution of Wigner matrices*, Probab. Theory Related Fields 155 (2013), no. 3–4, 543–582, [DOI](https://doi.org/10.1007/s00440-011-0407-y), Theorem 1.10 as the source cites it, the comparison theorem this extends.
- L. Erdős, H.-T. Yau and J. Yin, *Bulk universality for generalized Wigner matrices*, Probab. Theory Related Fields 154 (2012), no. 1–2, 341–407, [DOI](https://doi.org/10.1007/s00440-011-0390-3), Theorem 2.3 as the source cites it, the Green function comparison theorem the argument runs on.
