# The element ε of R and the cyclotomic character

Let $K$, $\bar K$, $R$ and $v = v_R$ be as in [Fontaine's ring R and its valuation](the-ring-r.md), and let $\varepsilon = (\varepsilon^{(n)})_{n \ge 0} \in R$ with $\varepsilon^{(0)} = 1$ and $\varepsilon^{(1)} \ne 1$, so that each $\varepsilon^{(n)}$ is a primitive $p^n$-th root of unity in $\bar K$ and $(\varepsilon^{(n+1)})^p = \varepsilon^{(n)}$. Then $v(\varepsilon - 1) = p/(p-1) > 1$, so $\varepsilon \in U_R^1$, and for every $g \in G_{K_0}$

$$g(\varepsilon) = \varepsilon^{\chi(g)}, \qquad g(\varepsilon - 1) = \varepsilon^{\chi(g)} - 1,$$

where $\chi \colon G_{K_0} \to \mathbb{Z}_p^\times$ is the cyclotomic character and $\varepsilon^{a}$ for $a \in \mathbb{Z}_p$ is defined through the $\mathbb{Z}_p$-module structure of $U_R^1$. Thus $\varepsilon^{\mathbb{Z}_p} \cong \mathbb{Z}_p(1)$ as $G_{K_0}$-modules. For $C = \mathbb{C}_p$ the element is defined on [Epsilon](../../../fontaine-s-map-and-de-rham-period-rings/epsilon.md).

## Depends on

- [Fontaine's ring R and its valuation](the-ring-r.md)
- [Valuation subgroups of Fontaine's unit group](valuation-subgroups-of-fontaines-unit-group.md), for $U_R^1$
- [p-adic exponentiation on principal units of Fontaine's ring](p-adic-exponentiation-on-principal-units-of-fontaines-ring.md), for the $\mathbb{Z}_p$-action and its restriction to $U_R^1$
- [Cyclotomic character and Tate twists](../../../../cyclotomic-character/exists-cyclotomic-character-tate-twists.md), for $\chi$ and $\mathbb{Z}_p(1)$

## Proof depends on

- $(\varepsilon - 1)^{(0)} = \lim_m (\varepsilon^{(m)} - 1)^{p^m}$ by the addition formula of [Fontaine's ring R and its valuation](the-ring-r.md), with $v(\varepsilon^{(m)} - 1) = 1/((p-1)p^{m-1})$ for $m \ge 1$, the valuation of $\zeta_{p^m} - 1$ for a primitive $p^m$-th root of unity.
- The definition of $\chi$ by $g(\zeta) = \zeta^{\chi(g)}$ for $p$-power roots of unity $\zeta$ ([Cyclotomic character and Tate twists](../../../../cyclotomic-character/exists-cyclotomic-character-tate-twists.md)), applied componentwise.

## Sources

- O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (preliminary version, June 24, 2009), <https://math.stanford.edu/~conrad/papers/notes.pdf>: Example 4.3.4 (p. 54; $\varepsilon$ with $\varepsilon^{(0)} = 1 \ne \varepsilon^{(1)}$ and $v_R(\varepsilon - 1) = p/(p-1)$, computed from the addition formula); §4.4, p. 62 (the Galois action $g(\varepsilon) = \varepsilon^{\chi(g)}$).
- For comparison, J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26), archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>: §5.2.2, the definition of $\varepsilon$ and $\pi = \varepsilon - 1$, Lemma 5.11 and (5.9) (pp. 120–121).
