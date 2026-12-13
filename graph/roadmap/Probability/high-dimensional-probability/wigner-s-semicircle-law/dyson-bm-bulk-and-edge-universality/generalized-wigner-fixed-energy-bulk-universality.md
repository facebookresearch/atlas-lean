# Generalized Wigner matrices have fixed-energy bulk universality

Fix $\beta\in\{1,2\}$ and, for every $N\ge2$, let $H_N=(h_{ij}^{(N)})_{i,j=1}^N$ be real symmetric for $\beta=1$ and complex Hermitian for $\beta=2$. Assume that the upper-triangular entries are independent and centered. Write

$$
s_{ij}^{(N)}:=\mathbb E|h_{ij}^{(N)}|^2.
$$

Suppose that there are constants $c,C>0$, independent of $N,i,j$, such that

$$
\sum_{i=1}^N s_{ij}^{(N)}=1,
\qquad
\frac{c}{N}\le s_{ij}^{(N)}\le\frac{C}{N}.
$$

In the complex Hermitian case, suppose that there are constants $c_0,C_0>0$ such that, for every $i\ne j$,

$$
c_0\operatorname{Var}(\operatorname{Im}h_{ij}^{(N)})
\le \operatorname{Var}(\operatorname{Re}h_{ij}^{(N)})
\le C_0\operatorname{Var}(\operatorname{Im}h_{ij}^{(N)}),
$$

and that the real and imaginary parts are either independent or jointly isotropic. Suppose also that, for one fixed $q\ge10$,

$$
\sup_{N,i,j}\mathbb E\left|\sqrt N\,h_{ij}^{(N)}\right|^q<\infty.
$$

Then the sequence $(H_N)_{N\ge2}$ has [fixed-energy bulk universality](fixed-energy-bulk-universality.md) in its symmetry class.

## Depends on

- [Fixed-energy bulk universality](fixed-energy-bulk-universality.md)

## Proof depends on

- [Gaussian-divisible fixed-energy correlation estimate](gaussian-divisible-fixed-energy-correlation-estimate.md)
- [Reverse Ornstein–Uhlenbeck moment matching with a matched variance profile](reverse-ornstein-uhlenbeck-moment-matching.md)
- [Fixed-energy correlation comparison](fixed-energy-correlation-comparison.md)

## Expansion

Theorem 2.2 in the authors' manuscript states convergence uniformly in the bulk energy. In the written proof, Lemma 4.2 and equation (4.7) supply the comparison only at each fixed energy. The final paragraph after equation (4.10) does supply the pointwise extension from compactly supported $W^{2,\infty}$ tests to continuous compactly supported tests, using smooth upper and lower approximations and local boundedness of the GOE limit. A source for the comparison uniformly in energy is still needed to obtain the theorem's uniform conclusion. In the real symmetric case, a matrix-level reverse Ornstein–Uhlenbeck step compatible with both exact column normalization and the conventional GOE normalization is also still needed.

## Sources

- P. Bourgade, L. Erdős, H.-T. Yau, and J. Yin, *Fixed energy universality for generalized Wigner matrices*, *Comm. Pure Appl. Math.* 69 (2016), no. 10, 1815–1881, [DOI](https://doi.org/10.1002/cpa.21624), Definition 2.1, equation (2.1), Theorem 2.2, and the proof after equations (4.8)–(4.10). The statement and locators were read in the authors' manuscript of 14 September 2015, posted at [cims.nyu.edu/~bourgade/papers/WignerDysonMehta.pdf](https://cims.nyu.edu/~bourgade/papers/WignerDysonMehta.pdf), whose numbering these locators follow; the relations were also checked in the TeX source of [arXiv:1407.5606v3](https://arxiv.org/abs/1407.5606v3). The published numbering was not checked. The source assumes one large fixed moment exponent and states immediately after (2.1) that $10$ suffices; the letter $q$ above avoids collision with correlation-function notation.
