# The Fontaine–Wintenberger theorem for the cyclotomic tower

Let $K_0$, $\bar K$, $R$, $\pi$, $K_0^{\mathrm{cyc}}$ and $H_{K_0}$ be as in [The invariants of R under the Galois group of the cyclotomic extension of K_0](h-invariants-of-r-for-the-cyclotomic-tower.md), let $G_{K_0} = \operatorname{Gal}(\bar K/K_0)$, let $E_0 = k((\pi)) \subset \operatorname{Frac} R$, and let $E_0^s$ be the separable closure of $E_0$ in $\operatorname{Frac} R$. Then $E_0^s$ is dense in $\operatorname{Frac} R$ and stable under $G_{K_0}$. Every $g \in H_{K_0}$ restricts to an element $g|_{E_0^s}$ of $\operatorname{Gal}(E_0^s/E_0)$, and $g \mapsto g|_{E_0^s}$ is an isomorphism $H_{K_0} \to \operatorname{Gal}(E_0^s/E_0)$.

## Depends on

- [Fontaine's ring R and its valuation](../period-rings/ring-r-and-b-dr/the-ring-r.md)
- [The element ε of R and the cyclotomic character](../period-rings/ring-r-and-b-dr/the-element-epsilon.md), for $\pi$
- [The invariants of R under the Galois group of the cyclotomic extension of K_0](h-invariants-of-r-for-the-cyclotomic-tower.md), for the setting and $E_0 \subset (\operatorname{Frac} R)^{H_{K_0}}$

## Proof depends on

- [The separable closure of k((π)) is dense in Frac R](fontaine-wintenberger-theorem-proof/density-of-the-separable-closure-of-e0.md), for the density of $E_0^s$
- [The Galois action on k((π)) and its separable closure in Frac R](fontaine-wintenberger-theorem-proof/galois-action-on-the-separable-closure-of-e0.md), for the stability of $E_0^s$ under $G_{K_0}$ and the restriction homomorphism $H_{K_0} \to \operatorname{Gal}(E_0^s/E_0)$
- [Injectivity of the restriction to the separable closure of k((π))](fontaine-wintenberger-theorem-proof/injectivity-of-the-restriction-map.md)
- [Surjectivity of the restriction to the separable closure of k((π))](fontaine-wintenberger-theorem-proof/surjectivity-of-the-restriction-map.md)

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, 2022 version (preface dated May 24, 2022),
  <https://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  - §5.2.3, Theorem 5.13, p. 122: "Let $E_0^s$ be the separable closure of $E_0 = k((\pi))$ in $\operatorname{Fr} R$, then $E_0^s$ is dense in $\operatorname{Fr} R$, and is stable under $G_{K_0}$. Moreover, for any $g \in \operatorname{Gal}(\overline{K}/K_0^{\mathrm{cyc}})$, $g|_{E_0^s} \in \operatorname{Gal}(E_0^s/E_0)$, and the map $\operatorname{Gal}(\overline{K}/K_0^{\mathrm{cyc}}) \to \operatorname{Gal}(E_0^s/E_0)$, $g \mapsto g|_{E_0^s}$ is an isomorphism."
  - its proof, pp. 122–123: "As $E_0^s$ is separably closed, $\widehat{E_0^s}$ is algebraically closed. Let $\overline{E}_0$ be the algebraic closure of $E_0$ in $\operatorname{Fr} R$. It is enough to check that $\overline{E}_0$ is dense in $\operatorname{Fr} R$"; "As $\overline{E}_0$ is algebraically closed, it suffices to show that $\theta_0(\mathcal{O}_{\overline{E}_0}) = \mathcal{O}_{\overline{K}}/p\mathcal{O}_{\overline{K}}$"; "By Krasner's Lemma, $\nu_n \in K_{0,n}(g_0^{-1}b)$"; "To prove $g(a) \in E_0^s$, it is enough to show $g(E_0) = E_0$, which follows from the fact $g(\pi) = (1+\pi)^{\chi(g)} - 1$"; "but the map $\theta_0 : \operatorname{Fr} R \to C$ is surjective, so $g$ acts trivially on $C$"; "If the above map is not onto, we have $E_0 \subsetneq F = (E_0^s)^H \subset (\operatorname{Fr} R)^H = \widehat{E_0^{\mathrm{rad}}}$, that is, $F$ is a separable proper extension of $E_0$ contained in $\widehat{E_0^{\mathrm{rad}}}$."
- Attribution, not read for this page: J.-M. Fontaine and J.-P. Wintenberger, *C. R. Acad. Sci. Paris* 288 (1979); J.-P. Wintenberger, *Ann. Sci. École Norm. Sup.* 16 (1983).
