# Frobenius maps the elements with all Frobenius iterates in Fil^0 into B_cris^+

With $B^+_{\mathrm{cris}} \subset B_{\mathrm{cris}}$, [Frobenius](frobenius-on-b-cris.md) $\varphi$ and $\operatorname{Fil}^0 B_{\mathrm{cris}} = B_{\mathrm{cris}} \cap B_{\mathrm{dR}}^+$ as in [Induced filtration on the crystalline period rings](induced-filtration-on-the-crystalline-period-rings.md), let $B^0_{\mathrm{cris}} = \{x \in B_{\mathrm{cris}} : \varphi^n(x) \in \operatorname{Fil}^0 B_{\mathrm{cris}} \text{ for all } n \in \mathbb{N}\}$. Then $B^+_{\mathrm{cris}} \subset B^0_{\mathrm{cris}}$, and $\varphi(B^0_{\mathrm{cris}}) \subset B^+_{\mathrm{cris}}$ if $p \ne 2$, while $\varphi^2(B^0_{\mathrm{cris}}) \subset B^+_{\mathrm{cris}}$ if $p = 2$.

## Depends on

- [Induced filtration on the crystalline period rings](induced-filtration-on-the-crystalline-period-rings.md)
- [The element t lies in A_cris, and the ring B_cris](t-in-a-cris.md)
- [The Frobenius endomorphism of A_cris, B_cris^+ and B_cris](frobenius-on-b-cris.md)

## Proof depends on

- [The element t lies in A_cris, and the ring B_cris](t-in-a-cris.md), for writing $x = t^{-r}p^{-j}y$ with $y \in A_{\mathrm{cris}}$; then $\varphi^n(y) \in \operatorname{Fil}^r$ for all $n$, so $y \in I^{[r]}$.
- [The ideals I^[r] of A_cris](ideals-i-r-of-a-cris.md), for $y = \sum_{m \ge 0} a_m t^{\{m+r\}}$ with $a_m \in W(R)$, $a_m \to 0$.
- [The Frobenius endomorphism of A_cris, B_cris^+ and B_cris](frobenius-on-b-cris.md), for $\varphi(t) = pt$, giving $\varphi x = p^{-j-r}\sum_m c_m \varphi(a_m) t^m$ with $v_p(c_m) \ge (m + r)(1 - 1/(p-1) - 1/(p-1)^2)$, which is $\ge 0$ for $p \ne 2$, so $\varphi x \in p^{-j-r}A_{\mathrm{cris}}$. For $p = 2$ the same estimate is needed for $\varphi^2$; Fontaine–Ouyang state that this case is analogous and do not write it out.

## Expansion

The statement rests only on Fontaine–Ouyang's book draft, cited below as context; it would be settled by Fontaine, *Le corps des périodes p-adiques*, Astérisque 223, Exposé II (locator to be checked).

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26), archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>: §7.2.3, Theorem 7.26 (1) (p. 169) with its proof (pp. 169–170).
