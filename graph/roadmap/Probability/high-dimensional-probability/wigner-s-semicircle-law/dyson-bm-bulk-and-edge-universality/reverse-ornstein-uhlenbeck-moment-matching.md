# Reverse Ornstein–Uhlenbeck moment matching with a matched variance profile

Fix $\beta\in\{1,2\}$. For every $N\ge2$, let $H_N=(h_{ij}^{(N)})_{i,j=1}^N$ be real symmetric for $\beta=1$ and complex Hermitian for $\beta=2$. Assume that the upper-triangular entries are independent and centered and that there are constants $c,C>0$, independent of $N,i,j$, such that

$$
s_{ij}^{(N)}:=\mathbb E|h_{ij}^{(N)}|^2,
\qquad
\frac{c}{N}\le s_{ij}^{(N)}\le\frac{C}{N}.
$$

In the complex case, assume that there are constants $c_0,C_0>0$, independent of $N,i,j$, such that, for every $i\ne j$,

$$
c_0\operatorname{Var}(\operatorname{Im}h_{ij}^{(N)})
\le \operatorname{Var}(\operatorname{Re}h_{ij}^{(N)})
\le C_0\operatorname{Var}(\operatorname{Im}h_{ij}^{(N)}),
$$

and that the real and imaginary parts are either independent or jointly isotropic. Suppose that, for one fixed $q\ge10$,

$$
\sup_{N,i,j}\mathbb E|\sqrt N\,h_{ij}^{(N)}|^q<\infty.
$$

For each $N$, let $G_N^{(s)}$ be an independent centered Gaussian matrix of the same symmetry class whose real and imaginary component variances agree entrywise with those of $H_N$. For every sufficiently small $t>0$ and every $N$, there is a matrix $\widetilde H_N$ with independent centered upper-triangular entries, the same entrywise variance profile as $H_N$, and Gaussian-decay tails such that

$$
\widetilde H_{t,N}=e^{-t/2}\widetilde H_N+\sqrt{1-e^{-t}}\,G_N^{(s)}
$$

has the following entrywise moment comparison with $H_N$. In the complex Hermitian case, for all nonnegative integers $a,b$ with $1\le a+b\le3$,

$$
\mathbb E\!\left[(\operatorname{Re}\sqrt N\,(\widetilde H_{t,N})_{ij})^a(\operatorname{Im}\sqrt N\,(\widetilde H_{t,N})_{ij})^b\right]
=
\mathbb E\!\left[(\operatorname{Re}\sqrt N\,h_{ij}^{(N)})^a(\operatorname{Im}\sqrt N\,h_{ij}^{(N)})^b\right],
$$

and, for $a+b=4$, the absolute difference of these moments is at most $C_4t$. The constant $C_4$ is independent of $t,N,i,j$. In the real symmetric case, take $b=0$. Equivalently, the corresponding unscaled fourth moments differ by at most $C_4N^{-2}t$. If the original complex entries have independent real and imaginary parts or isotropic laws, $\widetilde H_N$ may be chosen with the same property.

## Expansion

The proof still needs a page for the scalar moment construction of Erdős–Yau–Yin, Lemma 3.4, together with its entrywise assembly into the matched-variance Gaussian matrix and the complex-variable extension used by Bourgade–Erdős–Yau–Yin. In both symmetry classes, another missing step must join this matched-variance-profile Gaussian noise to the conventional GOE/GUE noise assumed by the [Gaussian-divisible fixed-energy correlation estimate](gaussian-divisible-fixed-energy-correlation-estimate.md).

## Sources

- L. Erdős, H.-T. Yau, and J. Yin, *Universality for generalized Wigner matrices with Bernoulli distribution*, *J. Combinatorics* 2 (2011), no. 1, 15–81; exact locators in [arXiv:1003.3813v7](https://arxiv.org/abs/1003.3813v7), Section 3, equation (3.2), and Lemma 3.4, for entrywise variance-profile-matched Gaussian noise, the scalar moment construction, and a fourth-moment constant independent of the noise parameter.
- P. Bourgade, L. Erdős, H.-T. Yau, and J. Yin, *Fixed energy universality for generalized Wigner matrices*, *Comm. Pure Appl. Math.* 69 (2016), no. 10, 1815–1881, [DOI](https://doi.org/10.1002/cpa.21624); exact locator in [arXiv:1407.5606v3](https://arxiv.org/abs/1407.5606v3), Section 4, proof of Theorem 2.2 immediately after Lemma 4.2, for Gaussian-decay tails and the extension to complex variables with independent components or isotropic law.
