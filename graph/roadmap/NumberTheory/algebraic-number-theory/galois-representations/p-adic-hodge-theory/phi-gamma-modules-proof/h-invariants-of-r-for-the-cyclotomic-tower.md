# The invariants of R under the Galois group of the cyclotomic extension of K_0

Let $K_0 = W(k)[1/p]$, $\bar K$, $R = R(\mathcal{O}_{\bar K}/p\mathcal{O}_{\bar K})$ and its valuation $v$ be as in [Fontaine's ring R and its valuation](../period-rings/ring-r-and-b-dr/the-ring-r.md), and let $\varepsilon$ and $\pi = \varepsilon - 1$ be the elements of $R$ of [The element ε of R and the cyclotomic character](../period-rings/ring-r-and-b-dr/the-element-epsilon.md). Let $K_0^{\mathrm{cyc}} = \bigcup_{n \ge 1} K_0(\varepsilon^{(n)}) \subset \bar K$ and $H_{K_0} = \operatorname{Gal}(\bar K/K_0^{\mathrm{cyc}})$, acting on $R$ and on $\operatorname{Frac} R$ through $g((x^{(n)})_n) = (g(x^{(n)}))_n$. Then $k[[\pi]] \subset R^{H_{K_0}}$ and $k((\pi)) \subset (\operatorname{Frac} R)^{H_{K_0}}$; let $k[[\pi]]^{\mathrm{rad}}$ and $k((\pi))^{\mathrm{rad}}$ be their perfect closures, obtained by adjoining all $p^n$-th roots, in $R$ and in $\operatorname{Frac} R$. Then:

1. $R^{H_{K_0}}$ is the completion of $k[[\pi]]^{\mathrm{rad}}$, and $(\operatorname{Frac} R)^{H_{K_0}}$ is the completion of $k((\pi))^{\mathrm{rad}}$, both taken inside the complete ring $R$ and field $\operatorname{Frac} R$;
2. for every $m \ge 0$, the projection $\theta_m \colon R = \varprojlim_{x \mapsto x^p} \mathcal{O}_{\bar K}/p\mathcal{O}_{\bar K} \to \mathcal{O}_{\bar K}/p\mathcal{O}_{\bar K}$, $(x_n)_{n \ge 0} \mapsto x_m$, maps $R^{H_{K_0}}$ onto $\mathcal{O}_{K_0^{\mathrm{cyc}}}/p\mathcal{O}_{K_0^{\mathrm{cyc}}}$.

## Depends on

- [Fontaine's ring R and its valuation](../period-rings/ring-r-and-b-dr/the-ring-r.md)
- [The element ε of R and the cyclotomic character](../period-rings/ring-r-and-b-dr/the-element-epsilon.md), for $\varepsilon$ and $\pi$

## Proof depends on

- [The invariants of R under the Galois group of an extension of K_0](invariants-of-r-under-a-subgroup.md), for $R^{H_{K_0}} = R(\mathcal{O}_{K_0^{\mathrm{cyc}}}/p\mathcal{O}_{K_0^{\mathrm{cyc}}})$, the inverse limit of the $\mathcal{O}_{K_0^{\mathrm{cyc}}}/p\mathcal{O}_{K_0^{\mathrm{cyc}}}$, with residue field $k$
- [The element ε of R and the cyclotomic character](../period-rings/ring-r-and-b-dr/the-element-epsilon.md), for $\pi \in R(\mathcal{O}_{K_0^{\mathrm{cyc}}}/p\mathcal{O}_{K_0^{\mathrm{cyc}}})$, so that $k[[\pi]] \subset R^{H_{K_0}}$
- the proof of Theorem 5.12: with $\varpi_n = \varepsilon^{(n)} - 1$, $\mathcal{O}_{K_0(\varepsilon^{(n)})} = W[\varpi_n]$, so $\mathcal{O}_{K_0^{\mathrm{cyc}}}/p\mathcal{O}_{K_0^{\mathrm{cyc}}}$ is generated as a $k$-algebra by the images $\pi_n$ of the $\varpi_n$, and $\pi_n = \theta_m(\pi^{p^{m-n}}) \in \theta_m(k[[\pi]]^{\mathrm{rad}})$; as $R^{H_{K_0}}$ is the inverse limit of the $\mathcal{O}_{K_0^{\mathrm{cyc}}}/p\mathcal{O}_{K_0^{\mathrm{cyc}}}$, both clauses follow

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, 2022 version (preface dated May 24, 2022),
  <https://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  - §5.2.2, Theorem 5.12, p. 121: "For $H = H_{K_0} = \operatorname{Gal}(\overline{K}/K_0^{\mathrm{cyc}})$, we have $\widehat{k[[\pi]]}^{\mathrm{rad}} = R^H$, $\widehat{k((\pi))}^{\mathrm{rad}} = (\operatorname{Fr} R)^H$. Moreover, for $m \in \mathbb{N}$, the projection map $\theta_m : R \to O_{\overline{K}}/pO_{\overline{K}}$, $\theta_m((x_n)_{n \in N}) = x_m$ has image $\theta_m(R^H) = \mathcal{O}_{K_0^{\mathrm{cyc}}}/p\mathcal{O}_{K_0^{\mathrm{cyc}}}$."
  - p. 121, before the theorem: "Then $R^H = R(\mathcal{O}_{K_0^{\mathrm{cyc}}}/p\mathcal{O}_{K_0^{\mathrm{cyc}}})$ whose residue field is $k$ by Proposition 5.9."
  - its proof, pp. 121–122: "Set $E_0 = k((\pi))$, $F = E_0^{\mathrm{rad}}$, $L = K_0^{\mathrm{cyc}} = \bigcup_{n \geq 1} K_0(\varepsilon^{(n)})$. It suffices to check that $\mathcal{O}_{\widehat{F}}$ is dense in $R^H$, or even that $\mathcal{O}_F$ is dense in $R^H$"; "Set $\varpi_n = \varepsilon^{(n)} - 1$, then $\mathcal{O}_{K_0}[\varepsilon^{(n)}] = W[\varpi_n]$"; "$\pi_n = \theta_m(\pi^{p^{m-n}}) \in \theta_m(k[[\pi]]^{\mathrm{rad}})$".
