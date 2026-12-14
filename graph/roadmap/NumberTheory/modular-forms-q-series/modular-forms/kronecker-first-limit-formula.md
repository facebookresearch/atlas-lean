# Kronecker's first limit formula

Let $z=x+iy$ with $y>0$, and put $Q_z(m,n)=|m+nz|^2/y$ for integer pairs $(m,n)$. For $(m,n)\ne(0,0)$, take $Q_z(m,n)^{-s}=\exp(-s\log Q_z(m,n))$. Write $Z(z,s)$ for the [continuation of the Epstein zeta function](epstein-zeta.md), which is initially the [sum of this series](has-sum-epstein-zeta.md) over nonzero pairs for $\operatorname{Re}s>1$.

For every real $\varepsilon>0$, the net of sums over finite sets of nonzero integer pairs, directed by inclusion, converges to $Z(z,s)$ uniformly on $\{s\in\mathbb C : \operatorname{Re}s\ge 1+\varepsilon\}$. In addition,

$$
\lim_{s\to1,\ s\ne1}\left(Z(z,s)-\frac{\pi}{s-1}\right)
=2\pi\left(\gamma-\log 2-\log\bigl(\sqrt{y}\,|\eta(z)|^2\bigr)\right),
$$

where $\gamma$ is the Euler–Mascheroni constant and $\eta(z)=e^{\pi iz/12}\prod_{n\ge1}(1-e^{2\pi inz})$ is the Dedekind eta function. The logarithms are real; the constant on the right is viewed in $\mathbb C$.

## Related topics

- [Analyticity of the continuation](analytic-at-epstein-zeta.md): for $z$ in the upper half-plane, $Z(z,\cdot)$ is analytic away from $1$.
- [Residue at $1$](tendsto-sub-one-mul-epstein-zeta.md): $(s-1)Z(z,s)\to\pi$ as $s\to1$ with $s\ne1$.
## Consequence (Siegel, Chapter 1, §2, formula (17))

The [continued Epstein zeta function is invariant under $\mathrm{SL}_2(\mathbb{Z})$](epstein-zeta-function-of-a-binary-form/epstein-zeta-smul.md) for every $s$. Comparing the finite parts at $s=1$ shows that $y^{1/4}|\eta(z)|$, or equivalently $\operatorname{Im}(z)|\eta(z)|^4$, is invariant under the same action. This is a consequence of the limit formula and modular invariance, not a separate conclusion of the linked Lean statement.

## Sources

- C. L. Siegel, *Lectures on advanced analytic number theory*, notes by S. Raghavan, Tata Institute of
  Fundamental Research Lectures on Mathematics 23, Bombay (1961, reissued 1965),
  <https://www.math.tifr.res.in/~publ/ln/tifr23.pdf> (copy:
  <https://www-users.cse.umn.edu/~garrett/m/mfms/notes_2013-14/Siegel_AdvAnNoTh.pdf>), Chapter 1, §1:
  Theorem 1 (p. 13) and its proof, which uses Proposition 1 (the constant term of $\zeta$ at $s = 1$),
  formula (6), Proposition 2 (Poisson summation), formulas (8)–(13) (pp. 6–10: the beta integral, the contours $\Gamma_\pm$
  of Fig. 1 along the banks of the cuts from $\pm i$ with a circle of radius $\frac{1}{2}$ around $\pm i$, the estimates (11)
  and (12), and the theorem of Weierstrass) and the duplication formula (p. 11); §2, formula (17) (p. 15).
