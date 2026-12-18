# Spectral gap from a logarithmic-time walk bound in $\mathrm{SL}_2(\mathbb{F}_p)$

Fix $C>0$ and $0<\varepsilon<1/2$. There are an integer $p_0$ and a number $0<\eta<1$, depending only on $C$ and $\varepsilon$, with the following property. Let $p\ge p_0$ be prime and let $G_p=\mathrm{SL}_2(\mathbb{F}_p)$ be the group of determinant-one $2\times 2$ matrices over $\mathbb{F}_p=\mathbb{Z}/p\mathbb{Z}$. Let $S_p$ be a nonempty subset of $G_p$ closed under inversion and not containing the identity. Write $\mu_p$ for the uniform probability measure on $S_p$ and $\mu_p^{*m}$ for the distribution of the ordered product of $m$ independent draws from $\mu_p$. Suppose some integer $m$ with $1\le m\le C\log p$, where $\log$ is the natural logarithm, satisfies

$$\left(\sum_{x\in G_p}\bigl(\mu_p^{*m}(x)\bigr)^2\right)^{1/2}\le |G_p|^{-1/2}p^{\varepsilon}.$$

Then every eigenvalue $\lambda$ of $T_pf(x)=|S_p|^{-1}\sum_{s\in S_p}f(s^{-1}x)$ on the subspace of complex-valued functions with $\sum_{x\in G_p}f(x)=0$ satisfies $|\lambda|\le 1-\eta$.

## Depends on

None.

## Proof depends on

- [Even-moment trace of a normalized Cayley walk](cayley-walk-even-moment-trace.md)
- [Even-time return probability of a symmetric walk](symmetric-walk-return-l2.md)
- [Frobenius representation lower bound and quasirandomness of $\mathrm{SL}_2(\mathbb{F}_p)$](frobenius-quasirandomness-sl2.md)

## Sources

- J. Bourgain and A. Gamburd, *Uniform expansion bounds for Cayley graphs of $\mathrm{SL}_2(\mathbb{F}_p)$*, Ann. of Math. 167(2) (2008), 625–642, doi:10.4007/annals.2008.167.625, Section 2, equations (4)–(6) and (12)–(15), pp. 628–630.
