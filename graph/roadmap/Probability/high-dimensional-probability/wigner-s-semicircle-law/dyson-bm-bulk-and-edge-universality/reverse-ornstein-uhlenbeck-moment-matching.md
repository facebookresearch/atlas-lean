# Reverse Ornstein–Uhlenbeck moment matching with a matched variance profile

Fix $\beta\in\{1,2\}$ and let $H=(h_{ij})_{i,j=1}^N$ be real symmetric for $\beta=1$ and complex Hermitian for $\beta=2$. Assume that the upper-triangular entries are independent and centered, that

$$
s_{ij}:=\mathbb E|h_{ij}|^2,
\qquad
\frac{c}{N}\le s_{ij}\le\frac{C}{N},
$$

and that, in the complex case, the real and imaginary parts of each off-diagonal entry have comparable variances and are either independent or jointly isotropic. Suppose that, for one fixed $q\ge10$,

$$
\sup_{N,i,j}\mathbb E|\sqrt N\,h_{ij}|^q<\infty.
$$

Let $G^{(s)}$ be an independent centered Gaussian matrix of the same symmetry class whose real and imaginary component variances agree entrywise with those of $H$. For every sufficiently small $t>0$, there is a matrix $\widetilde H$ with independent centered upper-triangular entries, the same entrywise variance profile as $H$, and Gaussian-decay tails such that

$$
\widetilde H_t=e^{-t/2}\widetilde H+\sqrt{1-e^{-t}}\,G^{(s)}
$$

has the following entrywise moment comparison with $H$. In the complex Hermitian case, for all nonnegative integers $a,b$ with $1\le a+b\le3$,

$$
\mathbb E\!\left[(\operatorname{Re}\sqrt N\,(\widetilde H_t)_{ij})^a(\operatorname{Im}\sqrt N\,(\widetilde H_t)_{ij})^b\right]
=
\mathbb E\!\left[(\operatorname{Re}\sqrt N\,h_{ij})^a(\operatorname{Im}\sqrt N\,h_{ij})^b\right],
$$

and, for $a+b=4$, the absolute difference of these moments is at most $Ct$. The constant $C$ is independent of $t,N,i,j$. In the real symmetric case, take $b=0$. Equivalently, the corresponding unscaled fourth moments differ by at most $C N^{-2}t$. If the original complex entries have independent real and imaginary parts or isotropic laws, $\widetilde H$ may be chosen with the same property.

## Expansion

The Gaussian matrix $G^{(s)}$ in this statement is matched to the variance profile and is generally not the conventional GOE or GUE used in the Gaussian-divisible fixed-energy estimate. A separate sourced matrix-level step is needed to use conventional Gaussian noise while preserving the exact column normalization required there. The cited fixed-energy article asserts that its matrix $\widetilde H$ satisfies Definition 2.1, but it does not supply this normalization reconciliation.

## Sources

- L. Erdős, H.-T. Yau, and J. Yin, *Universality for generalized Wigner matrices with Bernoulli distribution*, *J. Combinatorics* 2 (2011), no. 1, 15–81, Section 3, equation (3.2), and Lemma 3.4, for entrywise variance-profile-matched Gaussian noise, the scalar moment construction, and a fourth-moment constant independent of the noise parameter.
- P. Bourgade, L. Erdős, H.-T. Yau, and J. Yin, *Fixed energy universality for generalized Wigner matrices*, *Comm. Pure Appl. Math.* 69 (2016), no. 10, 1815–1881, [DOI](https://doi.org/10.1002/cpa.21624), Section 4, proof of Theorem 2.2 immediately after Lemma 4.2, for Gaussian-decay tails and the extension to complex variables with independent components or isotropic law. The relations were checked against the TeX source of [arXiv:1407.5606v3](https://arxiv.org/abs/1407.5606v3), and the wording and numbering were checked in the authors' manuscript dated 2015-09-14, which matches the published text.
