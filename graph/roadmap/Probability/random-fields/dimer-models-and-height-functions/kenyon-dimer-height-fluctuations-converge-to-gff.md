# Convergence of domino tiling height fluctuations to the 2D Gaussian free field

On Temperleyan approximations $P_\varepsilon \subset \varepsilon\mathbb{Z}^2$ of a smooth bounded Jordan domain $U$, the centered unrescaled Thurston height function of a uniform domino tiling converges in distribution as a random distribution to a constant multiple of the continuum zero-boundary Gaussian free field on $U$.

Let $U \subset \mathbb{C}$ be a bounded Jordan domain with smooth boundary, and for $\varepsilon \downarrow 0$ let $P_\varepsilon \subset \varepsilon\mathbb{Z}^2$ be Temperleyan polyominos approximating $U$. Let $h_\varepsilon : V^*(P_\varepsilon) \to \mathbb{Z}$ be Thurston's canonical integer height function on the lattice corners $V^*(P_\varepsilon)$ of the unit squares of $P_\varepsilon$ for a uniform random domino tiling (four consecutive integers around every square, with difference $3$ across edges crossed by a domino), and let $\bar{h}_\varepsilon(x) := \mathbb{E}[h_\varepsilon(x)]$.

Then for every smooth compactly supported test function $\phi \in C_c^\infty(U)$ (and jointly for any finite tuple of smooth test functions), as $\varepsilon \downarrow 0$, the discrete integral

$$
\varepsilon^2 \sum_{x \in V^*(P_\varepsilon)} \phi(x)\bigl(h_\varepsilon(x) - \bar{h}_\varepsilon(x)\bigr)
$$

converges in distribution (and with convergence of all moments) to the centered Gaussian random variable $\frac{4}{\sqrt{\pi}} \int_U \phi(z) F(z)\,dz$, where $F$ is the continuum zero-boundary Gaussian free field on $U$ normalized to have covariance $(-\Delta_U)^{-1}(z, w) = \frac{1}{2\pi}\log\frac{1}{|z - w|} + O(1)$. Under the convention where the continuum zero-boundary GFF $h$ has covariance $G_U(z, w) = \log\frac{1}{|z - w|} + \log\operatorname{CR}(z; U) + o(1)$ (so $F \stackrel{d}{=} \frac{1}{\sqrt{2\pi}} h$), the scaling limit of $h_\varepsilon - \bar{h}_\varepsilon$ has the law of $\frac{4}{\pi\sqrt{2}}\, h$ (and in the relative unit-step height convention $\tilde{h}_\varepsilon = h_\varepsilon / 4$, the limit is $\frac{1}{\pi\sqrt{2}}\, h$).

## Expansion

Break this GFF scaling-limit theorem into intermediate results:

1. **Test-function integration of multi-point height moments:** Show that integrating the $k$-point centered height moments against $\phi(z_1) \cdots \phi(z_k)$ commutes with the $\varepsilon \downarrow 0$ limit by controlling near-diagonal regions $|z_i - z_j| \le \eta$ via logarithmic variance bounds.
2. **Exact Gaussian Wick identity for all moments:** Prove that the limiting $k$-th moment of $\varepsilon^2 \sum_x \phi(x)(h_\varepsilon(x) - \bar{h}_\varepsilon(x))$ vanishes for odd $k$ and equals $(k - 1)!!\,\sigma(\phi)^k$ for even $k$, where $\sigma(\phi)^2 = \frac{16}{\pi}\iint_{U\times U} \phi(z) (-\Delta_U)^{-1}(z, w) \phi(w)\,dz\,dw$.
3. **Moment determinacy and joint finite-dimensional convergence:** Apply Carleman's condition (or the Cramér–Wold device for Gaussian moments) to conclude weak convergence of finite-dimensional linear pairings to the continuum zero-boundary GFF.
4. **Sobolev tightness:** Establish uniform $L^2$ bounds on negative-Sobolev norms to lift convergence in finite-dimensional distributions to weak convergence in $H^{-s}(U)$ ($s > 0$).

## Depends on

- [Asymptotics of Kenyon's inverse Kasteleyn coupling function on Temperleyan domains](kenyon-discrete-harmonic-coupling-function-asymptotics.md)
- [Thurston height function of a planar bipartite dimer configuration](thurston-dimer-height-function.md)
- [Continuum zero-boundary Gaussian free field](../gaussian-free-field/continuum-gaussian-free-field.md)

## Proof depends on

- [Asymptotics of Kenyon's inverse Kasteleyn coupling function on Temperleyan domains](kenyon-discrete-harmonic-coupling-function-asymptotics.md)
- [Kenyon's conformal invariance theorem for planar domino tilings](kenyon-conformal-invariance-of-domino-tilings.md)
- [Thurston height function of a planar bipartite dimer configuration](thurston-dimer-height-function.md)
- [Continuum zero-boundary Gaussian free field](../gaussian-free-field/continuum-gaussian-free-field.md)

## Sources

- R. Kenyon, *Dominos and the Gaussian free field*, Ann. Probab. 29 (2001), 1128–1137, [Project Euclid](https://doi.org/10.1214/aop/1015345599), Theorem 1.1 and Section 3.
- R. Kenyon, *Lectures on dimers*, in *Statistical Mechanics*, IAS/Park City Math. Ser. 16, Amer. Math. Soc. (2009), 191–230, [AMS](https://doi.org/10.1090/pcms/016/04), Section 4.
