# Laurent normal form for cohomology on a twistor line

**Lemma (Wolf, §2.2, eqs. (2.10)–(2.12) and Table 2.2).** Let $L_x\cong\mathbb{CP}^1$ be the twistor line of a point $x$ of complexified Minkowski space. Write $[s:t]=[\pi_{0'}:\pi_{1'}]$ for its homogeneous coordinates and $\mathcal O_{L_x}(k)$ for the line bundle whose sections are represented by degree-$k$ homogeneous holomorphic functions. Use the charts $s\ne0$ and $t\ne0$. For an integer $m\ge 2$, each class in $H^1(L_x,\mathcal O_{L_x}(-m))$ has a unique overlap representative of the form

$$
\sum_{j=1}^{m-1}\frac{a_j}{s^{m-j}t^j},\qquad a_j\in\mathbb C.
$$

Thus this group has dimension $m-1$. For every integer $k\ge -1$, $H^1(L_x,\mathcal O_{L_x}(k))=0$.

**Calculation.** In the coordinate $\zeta=t/s$, a degree-$(-m)$ representative is $s^{-m}$ times a Laurent series in $\zeta$. Terms with exponents $n\ge0$ extend to the $s\ne0$ chart. Terms with $n\le -m$ extend to the $t\ne0$ chart: in its trivialization, $s^{-m}\zeta^n=t^{-m}(s/t)^{-m-n}$. These are exactly the two ranges that can be removed by coboundaries, leaving the coefficients of $\zeta^{-1},\ldots,\zeta^{-m+1}$ unchanged. The standard two-chart cover of $\mathbb{CP}^1$ is Leray for these bundles, so the calculation is in sheaf cohomology; the vanishing range is recorded in Table 2.2.

## Depends on

- [Klein correspondence for complexified Minkowski space](klein-correspondence.md)
- [Leray criterion for a two-set cover](leray-criterion-for-a-two-set-cover.md)

## Sources

- M. Wolf, “A first course on twistors, integrability and gluon scattering amplitudes,” Journal of Physics A 43 (2010), 393001; arXiv:1001.3871v2, §2.2, eqs. (2.10)–(2.12), p. 14, and the paragraph after Theorem 2.1 and Table 2.2, p. 16. https://arxiv.org/pdf/1001.3871v2
- M. Atiyah, M. Dunajski and L. J. Mason, “Twistor theory at fifty: from contour integrals to twistor strings,” Proceedings of the Royal Society A 473 (2017), 20170530; arXiv:1704.07464v2, §2.3 and footnote 2, pp. 8–9. https://arxiv.org/pdf/1704.07464v2
