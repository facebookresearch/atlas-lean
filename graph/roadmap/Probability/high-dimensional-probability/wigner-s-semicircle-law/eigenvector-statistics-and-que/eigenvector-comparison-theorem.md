# Eigenvector comparison theorem

Say that a generalized Wigner ensemble satisfies the **level repulsion estimate** at an energy $E$ with $\gamma_k\le E\le\gamma_{k+1}$ for some $k\in[\![1,N]\!]$, as the source's Definition 5.1 fixes it, the $\gamma_k$ being the [classical semicircle quantiles](../local-laws-and-rigidity/classical-semicircle-eigenvalue-quantiles.md), when there is $\alpha_0>0$ such that for every $0<\alpha<\alpha_0$ there is $\delta>0$ with

$$\mathbb P\Bigl(\bigl|\{j:\lambda_j\in[E-N^{-2/3-\alpha}\hat k^{-1/3},\,E+N^{-2/3-\alpha}\hat k^{-1/3}]\}\bigr|\ge2\Bigr)\le N^{-\alpha-\delta},$$

where $\hat k=\min(k,N-k+1)$; it satisfies the estimate **uniformly** when this holds at every energy $E\in(-2,2)$. The source writes $\gamma_k$ for the classical locations without fixing a convention; under the convention of the linked page, $\gamma_{N+1}$ is undefined and no $k$ answers to an energy above $\gamma_N$ or below $\gamma_1$, which the source does not address.

Let $H^v$ and $H^w$ be **real symmetric** generalized Wigner ensembles, with $H^v$ satisfying the level repulsion estimate uniformly. Suppose their off-diagonal moments agree to third order, $\mathbb E_v(h_{ij}^p)=\mathbb E_w(h_{ij}^p)$ for $i\ne j$ and $p\le3$, their diagonal moments agree to second order, $\mathbb E_v(h_{ii}^p)=\mathbb E_w(h_{ii}^p)$ for $p\le2$, and their fourth off-diagonal moments agree up to $|\mathbb E_v(h_{ij}^4)-\mathbb E_w(h_{ij}^4)|\le N^{-2-a}$ for some $a>0$. Then there is $\varepsilon>0$, depending on $a$, such that for every integer $n$, every unit vector $\mathbf q\in\mathbb R^N$ and all indices $1\le j_1,\dots,j_n\le N$,

$$(\mathbb E_v-\mathbb E_w)\,\Theta\bigl(N\langle\mathbf q,\mathbf u_{j_1}\rangle^2,\dots,N\langle\mathbf q,\mathbf u_{j_n}\rangle^2\bigr)=O(N^{-\varepsilon}),$$

for every smooth $\Theta$ with $|\partial^{\mathbf m}\Theta(x)|\le C(1+|x|)^C$ for all multi-indices $|\mathbf m|\le5$.

## Depends on

- [Generalized Wigner matrices and stochastic domination](../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)
- [Classical semicircle eigenvalue quantiles](../local-laws-and-rigidity/classical-semicircle-eigenvalue-quantiles.md)

## Proof depends on

- [Isotropic local semicircle law](../local-laws-and-rigidity/isotropic-local-semicircle-law.md), which replaces the local semicircle law of the argument the source extends.
- Knowles and Yin's universality of bulk eigenvectors, Knowles–Yin, Theorem 1.10, whose Green function comparison for the resolvent entries $G_{ij}$ carries the argument; the source replaces the local semicircle law by the isotropic one to reach $\langle\mathbf q,G(z)\mathbf q\rangle$.

## Expansion

Break the proof down: state Knowles and Yin's comparison theorem, the isotropic Green function comparison that replaces its input, and the passage from resolvent entries at a small imaginary part to the eigenvector overlaps.

## Remarks

The source's claims beyond the statement above. Of the theorem, before stating it: "The following theorem is a slight extension of [22, Theorem 1.10] with the following modifications : (1) We slightly weaken the fourth moment matching condition. (2) The original theorem was only for components of eigenvectors; we allow the eigenvector to project to a fixed direction. (3) We state it for all energies in the entire spectrum. (4) We include an error bound for the comparison. (5) We state it only for eigenvectors with no involvement of eigenvalues. Theorem 5.2 can be proved using the argument in [22]; the only modification is to replace the local semicircle law used in [22] by the isotropic local semicircle law, Theorem 4.1."

Of the level repulsion estimate, after its definition: "We note that such level repulsion estimates for generalized Wigner matrices was proved near the edge (more precisely for $0\le\hat k\le N^{1/4}$) [7, Theorem 2.7] and in the bulk [16] via the universality of gap statistics. In the intermediate regime, the level repulsion in this sense has not been worked out although it is clear that the techniques developed in these papers can be adapted to prove such results."

## Sources

- In the quoted passage above, the source's [7] is P. Bourgade, L. Erdős and H.-T. Yau, *Edge Universality of Beta Ensembles*, *Communications in Mathematical Physics* 332 (2014), 261–353, which the source's bibliography lists under the title *Edge universality for generalized Wigner matrices*; its [16] is L. Erdős and H.-T. Yau, *Universality of local spectral statistics of random matrices*, *Bulletin of the AMS* 49 (2012), no. 3, 377–414. [7] was not read here; [16] was read in arXiv:1106.4986v4.
- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, read in [arXiv:1312.1301v6](https://arxiv.org/abs/1312.1301) of 10 January 2016, §5: Definition 5.1 for the level repulsion estimate and Theorem 5.2 for the comparison, with the paragraph between them. Published as *Communications in Mathematical Physics* 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6).
- A. Knowles and J. Yin, *Eigenvector distribution of Wigner matrices*, read in [arXiv:1102.0057v4](https://arxiv.org/abs/1102.0057) of 15 November 2011, Theorem 1.10, the result the source extends: it matches the first four off-diagonal moments in the mixed form $\mathbb E_v\bar h_{ij}^l h_{ij}^u=\mathbb E_w\bar h_{ij}^l h_{ij}^u$ for $0\le l+u\le4$, restricts the indices to the bulk, and concludes a limit rather than a rate. Published as *Probability Theory and Related Fields* 155 (2013), no. 3–4, 543–582, [DOI](https://doi.org/10.1007/s00440-011-0407-y).
