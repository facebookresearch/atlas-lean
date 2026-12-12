# Reverse Ornstein–Uhlenbeck moment matching

Fix $\beta\in\{1,2\}$ and let $H=(N^{-1/2}\theta_{ij})_{i,j=1}^N$ be a real symmetric ($\beta=1$) or complex Hermitian ($\beta=2$) generalized Wigner matrix. Its upper-triangular entries are independent and centered; their variances are column-normalized and satisfy

$$
\sum_{i=1}^N\mathbb{E}|H_{ij}|^2=1,
\qquad
cN^{-1}\le\mathbb{E}|H_{ij}|^2\le CN^{-1}.
$$

In the complex case, the real and imaginary parts of each off-diagonal entry have comparable variances and are either independent or jointly isotropic. Assume also that, for one fixed $p\ge10$,

$$
\sup_{N,i,j}\mathbb{E}|\theta_{ij}|^p<\infty.
$$

This fixed-$p$ condition is weaker than the all-moments hypothesis on the linked general generalized-Wigner page. For every sufficiently small $t>0$, there is a generalized Wigner matrix $\widetilde H=(N^{-1/2}\widetilde\theta_{ij})_{i,j=1}^N$ with independent upper-triangular entries and Gaussian-decay tails such that, for an independent GOE or GUE matrix $G_N$ of the same symmetry class,

$$
\widetilde H_t=e^{-t/2}\widetilde H+\sqrt{1-e^{-t}}\,G_N
$$

has the following entrywise moment comparison with $H$. In the complex Hermitian case, for every pair of nonnegative integers $a,b$ with $1\le a+b\le3$,

$$
\mathbb E\!\left[(\operatorname{Re}\sqrt N\,(\widetilde H_t)_{ij})^a(\operatorname{Im}\sqrt N\,(\widetilde H_t)_{ij})^b\right]
=
\mathbb E\!\left[(\operatorname{Re}\theta_{ij})^a(\operatorname{Im}\theta_{ij})^b\right],
$$

and for $a+b=4$ the absolute difference of these two moments is at most $C t$, with $C$ independent of $N,i,j$. Equivalently, the corresponding unscaled fourth moments of the matrix entries differ by at most $C N^{-2}t$. In the real symmetric case, take $b=0$. If the real and imaginary parts of the original complex entries are independent, or if their joint law is isotropic, $\widetilde H$ may be chosen with the same property. Furthermore, both $\widetilde H$ and $\widetilde H_t$ satisfy the generalized-Wigner conditions in Definition 2.1 and the fixed-$p$ decay condition (2.1).

## Depends on

- [Gaussian-divisible Wigner matrices and matrix Ornstein–Uhlenbeck flow](gaussian-divisible-matrix-and-ou-flow.md)
- [Generalized Wigner matrices and stochastic domination](../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)

## Sources

- P. Bourgade, L. Erdős, H.-T. Yau, and J. Yin, *Fixed energy universality for generalized Wigner matrices*, *Comm. Pure Appl. Math.* 69 (2016), no. 10, 1815–1881, [DOI](https://doi.org/10.1002/cpa.21624), Section 4, proof of Theorem 2.2 immediately after Lemma 4.2, including the three scalar moment properties and their complex extension (manuscript pp. 22–23). Read in the [authors' manuscript](https://cims.nyu.edu/~bourgade/papers/WignerDysonMehta.pdf) (2015-09-14, the later version than arXiv v3), whose numbering these locators follow; the published numbering and text were not checked.
- L. Erdős, H.-T. Yau, and J. Yin, *Universality for generalized Wigner matrices with Bernoulli distribution*, *J. Combinatorics* 2 (2011), no. 1, 15–81, Lemma 3.4, for the scalar reverse-heat-flow construction.
