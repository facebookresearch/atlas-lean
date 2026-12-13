# Asymptotic Gaussianity of eigenvector entries of generalized Wigner matrices

For any generalized Wigner matrix, any fixed finite collection of normalized eigenvector projections $\sqrt{N}|\langle \mathbf{q}, \mathbf{u}_{k_1} \rangle|, \dots, \sqrt{N}|\langle \mathbf{q}, \mathbf{u}_{k_m} \rangle|$ along a real unit vector $\mathbf{q} \in \mathbb{R}^N$ has the moments of independent standard Gaussians in the limit, for indices in $\mathbb{T}_N$ (bulk and edge).

Let $H$ be an $N \times N$ generalized Wigner matrix ($N \ge 2$) of symmetry class $\beta \in \{1, 2\}$ satisfying Bourgade–Yau Definition 1.1 (doubly stochastic variance profile $c_1 N^{-1} \le s_{ij} \le C_1 N^{-1}$, uniform finite moments, and the non-degenerate $2 \times 2$ real-imaginary covariance bound for $\beta = 2$), and let $(\mathbf{u}_1, \dots, \mathbf{u}_N)$ be an orthonormal eigenbasis of $H$. Fix an integer $m \ge 1$, a real polynomial $P : \mathbb{R}^m \to \mathbb{R}$, and any deterministic unit vector $\mathbf{q} \in \mathbb{R}^N$. Let $(Z_1, \dots, Z_m)$ be i.i.d. standard real normal $\mathcal{N}(0, 1)$ (for $\beta = 1$) or standard complex normal $\mathcal{N}_{\mathbb{C}}(0, 1)$ (for $\beta = 2$, so $\mathbb{E}|Z_j|^2 = 1$; equivalently $\frac{1}{\sqrt{2}}(\mathscr{N}_j^{(1)} + i \mathscr{N}_j^{(2)})$). Then there exist $\delta > 0$ (depending only on the ensemble) and $\varepsilon = \varepsilon(P) > 0$ such that for all sufficiently large $N$, uniformly over all index sets $\{k_1, \dots, k_m\} \subset \mathbb{T}_N := \llbracket 1, N^{1/4} \rrbracket \cup \llbracket N^{1 - \delta}, N - N^{1 - \delta} \rrbracket \cup \llbracket N - N^{1/4}, N \rrbracket$ of size $m$ and all unit vectors $\mathbf{q} \in \mathbb{R}^N$,

$$
\Bigl|\mathbb{E}\Bigl[P\bigl(N|\langle \mathbf{q}, \mathbf{u}_{k_1}\rangle|^2, \dots, N|\langle \mathbf{q}, \mathbf{u}_{k_m}\rangle|^2\bigr)\Bigr] - \mathbb{E}\Bigl[P\bigl(|Z_1|^2, \dots, |Z_m|^2\bigr)\Bigr]\Bigr| \le N^{-\varepsilon}.
$$

## Depends on

- [Generalized Wigner matrices and stochastic domination](../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)
- [The multivariate Gaussian density](../../../distributions/continuous/multivariate-normal-distribution/gaussian-density/multivariate-gaussian-eq-with-density.md)

## Proof depends on

- [Generalized Wigner matrices and stochastic domination](../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)
- [Gaussian-divisible Wigner matrices and matrix Ornstein–Uhlenbeck flow](../dyson-bm-bulk-and-edge-universality/gaussian-divisible-matrix-and-ou-flow.md)
- [Green function comparison theorem for Wigner matrices](../dyson-bm-bulk-and-edge-universality/green-function-comparison-theorem.md)
- [Maximum principle and finite-speed relaxation of the eigenvector moment flow](emf-maximum-principle-and-finite-speed-propagation.md)
- [Asymptotic normality of Gaussian-divisible eigenvectors](gaussian-divisible-eigenvector-normality.md), the first stage, stated for the symmetric class; the source obtains the Hermitian class by the same arguments with notational changes (§4, opening sentence).
- [Eigenvector comparison theorem](eigenvector-comparison-theorem.md), the second stage, which removes the Gaussian component by matching moments; it is stated for generalized Wigner ensembles of either symmetry class.
- The level repulsion estimate of the second stage, on the index set $\mathbb T_N$: the source assumes it there (§5, after Definition 5.1), citing P. Bourgade, L. Erdős and H.-T. Yau, *Edge universality for generalized Wigner matrices*, *Communications in Mathematical Physics* 332 (2014), 261–353, Theorem 2.7, for $0\le\hat k\le N^{1/4}$, and L. Erdős and H.-T. Yau, *Universality of local spectral statistics of random matrices*, *Bulletin of the American Mathematical Society* 49 (2012), no. 3, 377–414, for the bulk. The graph has no page for either range.
- The moment-matching lemma that supplies an initial generalized Wigner matrix whose flow at time $t$ matches the target in its first three moments and in the fourth up to $N^{-c}$: the source applies it in §5.2, citing L. Erdős, H.-T. Yau and J. Yin, *Universality for generalized Wigner matrices with Bernoulli distribution*, *Journal of Combinatorics* 2 (2011), no. 1, 15–81, Lemma 3.4. The graph has no page for it.

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, read in [arXiv:1312.1301v6](https://arxiv.org/abs/1312.1301) of 10 January 2016, §1, Theorem 1.2 and Corollary 1.3, which state both symmetry classes, and §5.2 for the two stages combined. Published as Comm. Math. Phys. 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6).
- A. Knowles and J. Yin, *Eigenvector distribution of Wigner matrices*, read in [arXiv:1102.0057v4](https://arxiv.org/abs/1102.0057) of 15 November 2011, Theorem 1.10, the bulk comparison under four-moment matching that the second stage extends. Published as Probab. Theory Related Fields 155 (2013), no. 3–4, 543–582, [DOI](https://doi.org/10.1007/s00440-011-0407-y).
