# The invariants of R under the Galois group of an extension of K_0

Let $K_0 = W(k)[1/p]$, $\bar K$, $C$, $R = R(\mathcal{O}_{\bar K}/p\mathcal{O}_{\bar K})$ and its valuation be as in [Fontaine's ring R and its valuation](../period-rings/ring-r-and-b-dr/the-ring-r.md), with $G_{K_0} = \operatorname{Gal}(\bar K/K_0)$ acting on $R$ and on $\operatorname{Frac} R$ through $g((x^{(n)})_{n}) = (g(x^{(n)}))_{n}$. Let $L$ be an extension of $K_0$ contained in $\bar K$, with ring of integers $\mathcal{O}_L$ and residue field $k_L$, and let $H = \operatorname{Gal}(\bar K/L)$. Then, inside $R$ and $\operatorname{Frac} R$,

$$R^H = R(\mathcal{O}_L/p\mathcal{O}_L), \qquad (\operatorname{Frac} R)^H = \operatorname{Frac}\bigl(R(\mathcal{O}_L/p\mathcal{O}_L)\bigr),$$

and the residue field of $R^H$ is $k_L = \bar k^H$.

## Depends on

- [Fontaine's ring R and its valuation](../period-rings/ring-r-and-b-dr/the-ring-r.md)

## Proof depends on

- [Fontaine's ring R and its valuation](../period-rings/ring-r-and-b-dr/the-ring-r.md), for $R$ as the sequences $x = (x^{(n)})_{n}$ with $x^{(n)} \in \mathcal{O}_C$, $\operatorname{Frac} R$ as those with $x^{(n)} \in C$, and the componentwise action $h(x) = (h(x^{(n)}))_{n}$, so that $x$ is $H$-invariant exactly when every $x^{(n)}$ lies in $(\mathcal{O}_C)^H$ (resp. $C^H$)
- [The Ax–Sen–Tate theorem for a closed subgroup](../../galois-invariants-of-the-p-adic-complex-numbers/forall-mem-map-eq-iff-mem-closure-fixed-2.md), for $C^H = \hat L$, whence $(\mathcal{O}_C)^H = \mathcal{O}_{\hat L}$, whose reduction modulo $p$ is $\mathcal{O}_L/p\mathcal{O}_L$
- [The residue section in Fontaine's ring](../period-rings/ring-r-and-b-dr/residue-section-in-fontaines-ring.md), for the section $\bar k \hookrightarrow R$ of $R \to \bar k$, which induces $k_L \hookrightarrow R^H \to k_L$ with composite the identity, so the residue field of $R^H$ is $k_L$

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, 2022 version (preface dated May 24, 2022),
  <https://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  - §5.2.1, Proposition 5.9, p. 119: "Let $L$ be an extension of $K_0$ contained in $\overline{K}$ and let $H = \operatorname{Gal}(\overline{K}/L)$. Then $R^H = R(\mathcal{O}_L/p\mathcal{O}_L)$, $(\operatorname{Fr} R)^H = \operatorname{Frac}(R(\mathcal{O}_L/p\mathcal{O}_L))$. The residue field of $R^H$ is $k_L = \bar k^H$, the residue field of $L$."
  - its proof, p. 120: "For $h \in H$, $h(x) = (h(x^{(n)}))_{n \in \mathbb{N}}$. Hence $x \in R^H$ (resp. $\operatorname{Fr} R^H$) $\iff$ $x^{(n)} \in (\mathcal{O}_C)^H$ (resp. $C^H$), for all $n \in N$, then the first assertion follows from the fact $C^H = \widehat{L}$, $(\mathcal{O}_C)^H = \mathcal{O}_{C^H} = \mathcal{O}_{\widehat{L}} = \varinjlim_n \mathcal{O}_L/p^n\mathcal{O}_L$. The map $\bar k \hookrightarrow R \twoheadrightarrow \bar k$ induces the map $k_L \hookrightarrow R^H \twoheadrightarrow k_L$, and the composition map is nothing but the identity map, so the residue field of $R^H$ is $k_L$."
