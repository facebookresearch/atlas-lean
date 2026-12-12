# Aizenman-Duminil-Copin marginal triviality in four dimensions

In four dimensions, scaling limits of the critical Ising model are Gaussian; the proof improves the tree-diagram bound on the four-point Ursell function by a power of the truncated bubble diagram.

**Theorem (Aizenman–Duminil-Copin).** Consider the nearest-neighbour ferromagnetic Ising model on $\mathbb Z^4$ with zero external field at inverse temperature $\beta\le\beta_c$, with correlation length $\xi(\beta)\in(0,\infty]$, two-point function $\langle\sigma_x\sigma_y\rangle_\beta$ and four-point Ursell function $U_4^\beta(x,y,z,t)=\langle\sigma_x\sigma_y\sigma_z\sigma_t\rangle_\beta-\langle\sigma_x\sigma_y\rangle_\beta\langle\sigma_z\sigma_t\rangle_\beta-\langle\sigma_x\sigma_z\rangle_\beta\langle\sigma_y\sigma_t\rangle_\beta-\langle\sigma_x\sigma_t\rangle_\beta\langle\sigma_y\sigma_z\rangle_\beta$. For $L\ge1$ let $\Lambda_L$ be the box of side $L$ and $B_L(\beta)=\sum_{x\in\Lambda_L}\langle\sigma_0\sigma_x\rangle_\beta^2$ the truncated bubble diagram. There are $c,C>0$ such that for every $\beta\le\beta_c$, every $L\le\xi(\beta)$, and all $x,y,z,t\in\mathbb Z^4$ at mutual distances larger than $L$,

$$|U_4^\beta(x,y,z,t)|\le\frac{C}{B_L(\beta)^{c}}\sum_{u\in\mathbb Z^4}\langle\sigma_u\sigma_x\rangle_\beta\langle\sigma_u\sigma_y\rangle_\beta\langle\sigma_u\sigma_z\rangle_\beta\langle\sigma_u\sigma_t\rangle_\beta .$$

Moreover, with the common normalization $\Sigma_L=\langle(\sum_{x\in\Lambda_L}\sigma_x)^2\rangle_\beta$ and the smeared fields $T_{f,L}=\Sigma_L^{-1/2}\sum_{x\in\mathbb Z^4}f(x/L)\sigma_x$ for continuous compactly supported $f:\mathbb R^4\to\mathbb R$, if $L_k\to\infty$ and $\beta_k\le\beta_c$ with $L_k\le\xi(\beta_k)$, then every subsequential limit, in joint distribution for every finite family of test functions, of $(T_{f,L_k})_f$ under $\langle\cdot\rangle_{\beta_k}$ is a centered Gaussian field. The corresponding statement for lattice $\varphi^4$ fields is a separate theorem of the same paper and is not asserted here.

## Expansion

Recall the random current representation and Aizenman's tree-diagram bound, which expresses the Ursell function through the probability that the clusters of two independent random currents intersect. Show by a multiscale analysis below the correlation length that, on many regular scales, the intersection of two current clusters is avoided with probability bounded below independently at each scale, which yields a factor polynomial in the truncated bubble diagram. Deduce the characteristic-function estimate for single smeared fields and, by linearity in the test function, joint Gaussianity of subsequential limits for finitely many test functions.

## Depends on

- [Current: a multiplicity in $\mathbb{N}$ for each unordered pair](../../../StatisticalMechanics/random-currents-and-sharpness/random-currents-and-the-switching-lemma/current.md)
- [Spontaneous magnetization of the Ising model](../../../StatisticalMechanics/gibbs-states-and-phase-transitions/phase-transition-of-the-ising-model/magnetization.md)

## Proof depends on

- [Switching lemma for multigraph currents](../../../StatisticalMechanics/random-currents-and-sharpness/random-currents-and-the-switching-lemma/switching-lemma.md)
- [Current: a multiplicity in $\mathbb{N}$ for each unordered pair](../../../StatisticalMechanics/random-currents-and-sharpness/random-currents-and-the-switching-lemma/current.md)
- [Continuity of the Ising spontaneous magnetization at the critical point](continuity-of-ising-spontaneous-magnetization.md)

## Sources

- M. Aizenman and H. Duminil-Copin, Marginal triviality of the scaling limits of critical 4D Ising and phi^4_4 models, Annals of Mathematics 194 (2021), 163-235, Theorem 1.3 and equations (1.24)-(1.25), equations (1.14)-(1.15), and Proposition 1.4 with equations (1.26)-(1.27), <https://doi.org/10.4007/annals.2021.194.1.3>.
