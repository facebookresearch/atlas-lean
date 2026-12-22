# Lee's filtered Frobenius algebra deformation

Lee's Frobenius algebra $A_{\mathrm{Lee}} = \mathbb{Q}[X]/(X^2 - 1)$ deforms Khovanov's algebra by adding degree-$+4$ terms to multiplication and comultiplication, yielding a filtered semisimple Frobenius algebra over $\mathbb{Q}$ with orthogonal basis $a = X + 1, b = X - 1$.

Over $\mathbb{Q}$ (or any field of characteristic $\ne 2$), let $A_{\mathrm{Lee}} = \mathbb{Q}[X]/(X^2 - 1)$ with the underlying quantum grading $\deg_q(1) = +1$, $\deg_q(X) = -1$ and the descending filtration $F^p A_{\mathrm{Lee}} = \bigoplus_{j \ge p} (A_{\mathrm{Lee}})_j$. Its Frobenius operations are the $(h, t) = (0, 1)$ specialization of the universal Frobenius extension:

$$
m_{\mathrm{Lee}}(1 \otimes 1) = 1, \quad m_{\mathrm{Lee}}(1 \otimes X) = m_{\mathrm{Lee}}(X \otimes 1) = X, \quad m_{\mathrm{Lee}}(X \otimes X) = 1,
$$

$$
\Delta_{\mathrm{Lee}}(1) = 1 \otimes X + X \otimes 1, \qquad \Delta_{\mathrm{Lee}}(X) = X \otimes X + 1 \otimes 1,
$$

with unit $\iota(1) = 1$ and counit $\varepsilon(1) = 0, \varepsilon(X) = 1$. Writing $m_{\mathrm{Lee}} = m + m'$ and $\Delta_{\mathrm{Lee}} = \Delta + \Delta'$, the undeformed terms $m, \Delta$ have quantum degree $-1$, while the perturbation terms $m'(X \otimes X) = 1$ and $\Delta'(X) = 1 \otimes 1$ have quantum degree $+3 = (-1) + 4$. Thus both $m_{\mathrm{Lee}}$ and $\Delta_{\mathrm{Lee}}$ are filtered maps of filtered degree $-1$.

Setting $a = X + 1$ and $b = X - 1$ (which form a basis of $A_{\mathrm{Lee}}$ over $\mathbb{Q}$ since $2$ is invertible) diagonalizes the Frobenius structure:

$$
m_{\mathrm{Lee}}(a \otimes a) = 2a, \quad m_{\mathrm{Lee}}(b \otimes b) = -2b, \quad m_{\mathrm{Lee}}(a \otimes b) = m_{\mathrm{Lee}}(b \otimes a) = 0,
$$

$$
\Delta_{\mathrm{Lee}}(a) = a \otimes a, \qquad \Delta_{\mathrm{Lee}}(b) = b \otimes b.
$$

## Depends on

- [Khovanov's graded rank-two Frobenius algebra](../khovanov-homology/khovanov-graded-frobenius-algebra.md)
- [Khovanov's universal rank-two Frobenius extension](../bar-natan-cobordisms/universal-frobenius-extension-and-bar-natan-deformation.md)

## Proof depends on

None.

## Sources

- E. S. Lee, *An endomorphism of the Khovanov invariant*, Adv. Math. 197 (2005), no. 2, 554-586, Section 4, [doi:10.1016/j.aim.2004.10.015](https://doi.org/10.1016/j.aim.2004.10.015).
- J. Rasmussen, *Khovanov homology and the slice genus*, Invent. Math. 182 (2010), no. 2, 419-447, Section 2.3, [doi:10.1007/s00222-010-0275-6](https://doi.org/10.1007/s00222-010-0275-6).
