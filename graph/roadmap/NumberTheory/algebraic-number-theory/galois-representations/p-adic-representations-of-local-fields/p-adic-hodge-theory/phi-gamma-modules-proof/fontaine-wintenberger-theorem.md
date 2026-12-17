# The Fontaine–Wintenberger theorem for the cyclotomic tower

Let $K_0$, $\bar K$, $R$, $\pi$, $K_0^{\mathrm{cyc}}$ and $H_{K_0}$ be as in [The invariants of R under the Galois group of the cyclotomic extension of K_0](h-invariants-of-r-for-the-cyclotomic-tower.md), let $G_{K_0} = \operatorname{Gal}(\bar K/K_0)$, let $E_0 = k((\pi)) \subset \operatorname{Frac} R$, and let $E_0^s$ be the separable closure of $E_0$ in $\operatorname{Frac} R$. Then $E_0^s$ is dense in $\operatorname{Frac} R$ and stable under $G_{K_0}$. Every $g \in H_{K_0}$ restricts to an element $g|_{E_0^s}$ of $\operatorname{Gal}(E_0^s/E_0)$, and $g \mapsto g|_{E_0^s}$ is an isomorphism $H_{K_0} \to \operatorname{Gal}(E_0^s/E_0)$.

## Depends on

- [Fontaine's ring R and its valuation](../period-rings/ring-r-and-b-dr/the-ring-r.md)
- [The element ε of R and the cyclotomic character](../period-rings/ring-r-and-b-dr/the-element-epsilon.md), for $\pi$
- [The invariants of R under the Galois group of the cyclotomic extension of K_0](h-invariants-of-r-for-the-cyclotomic-tower.md), for the setting and $E_0 \subset (\operatorname{Frac} R)^{H_{K_0}}$

## Proof depends on

- [The fraction field of R is algebraically closed](../period-rings/ring-r-and-b-dr/frac-r-is-algebraically-closed.md), so the algebraic closure $\overline{E}_0$ of $E_0$ in $\operatorname{Frac} R$ is algebraically closed, and $\theta_0(\mathcal{O}_{\overline{E}_0}) = \mathcal{O}_{\bar K}/p\mathcal{O}_{\bar K}$ gives the density of $\overline{E}_0$, hence of $E_0^s$, whose completion is algebraically closed
- [Fontaine's ring R and its valuation](../period-rings/ring-r-and-b-dr/the-ring-r.md), for $R$ as the inverse limit of $\mathcal{O}_{\bar K}/p\mathcal{O}_{\bar K}$, the surjectivity of $\theta_0 \colon \operatorname{Frac} R \to C$ used for the injectivity, and the continuity of the action
- [The element ε of R and the cyclotomic character](../period-rings/ring-r-and-b-dr/the-element-epsilon.md), for $g(\pi) = (1+\pi)^{\chi(g)} - 1$, hence $g(E_0) = E_0$ and the stability of $E_0^s$
- [Krasner's lemma for closest conjugates](../../../../../p-adic-numbers/krasner-s-lemma/adjoin-le.md), for $\nu_n \in K_{0,n}(g_0^{-1}b)$ in the proof of (5.10)
- [Galois conjugates of uniformizers along the cyclotomic tower](conjugates-of-uniformizers-along-the-cyclotomic-tower.md), for (5.10)
- [The invariants of R under the Galois group of the cyclotomic extension of K_0](h-invariants-of-r-for-the-cyclotomic-tower.md), for $(\operatorname{Frac} R)^{H_{K_0}} = \widehat{E_0^{\mathrm{rad}}}$ in the surjectivity
- [No separable extension inside the completed perfect closure](no-separable-extension-in-the-completed-perfect-closure.md), applied to $E_0$, for the surjectivity: otherwise $E_0 \subsetneq (E_0^s)^{H_{K_0}} \subset \widehat{E_0^{\mathrm{rad}}}$

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, 2022 version (preface dated May 24, 2022),
  <https://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  - §5.2.3, Theorem 5.13, p. 122: "Let $E_0^s$ be the separable closure of $E_0 = k((\pi))$ in $\operatorname{Fr} R$, then $E_0^s$ is dense in $\operatorname{Fr} R$, and is stable under $G_{K_0}$. Moreover, for any $g \in \operatorname{Gal}(\overline{K}/K_0^{\mathrm{cyc}})$, $g|_{E_0^s} \in \operatorname{Gal}(E_0^s/E_0)$, and the map $\operatorname{Gal}(\overline{K}/K_0^{\mathrm{cyc}}) \to \operatorname{Gal}(E_0^s/E_0)$, $g \mapsto g|_{E_0^s}$ is an isomorphism."
  - its proof, pp. 122–123: "As $E_0^s$ is separably closed, $\widehat{E_0^s}$ is algebraically closed. Let $\overline{E}_0$ be the algebraic closure of $E_0$ in $\operatorname{Fr} R$. It is enough to check that $\overline{E}_0$ is dense in $\operatorname{Fr} R$"; "As $\overline{E}_0$ is algebraically closed, it suffices to show that $\theta_0(\mathcal{O}_{\overline{E}_0}) = \mathcal{O}_{\overline{K}}/p\mathcal{O}_{\overline{K}}$"; "By Krasner's Lemma, $\nu_n \in K_{0,n}(g_0^{-1}b)$"; "To prove $g(a) \in E_0^s$, it is enough to show $g(E_0) = E_0$, which follows from the fact $g(\pi) = (1+\pi)^{\chi(g)} - 1$"; "but the map $\theta_0 : \operatorname{Fr} R \to C$ is surjective, so $g$ acts trivially on $C$"; "If the above map is not onto, we have $E_0 \subsetneq F = (E_0^s)^H \subset (\operatorname{Fr} R)^H = \widehat{E_0^{\mathrm{rad}}}$, that is, $F$ is a separable proper extension of $E_0$ contained in $\widehat{E_0^{\mathrm{rad}}}$."
