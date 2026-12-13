# Transcendence of u over the fraction field of B_cris

Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang, $u = \log[\varpi] \in B_{\mathrm{dR}}^+$ as in [Fontaine's logarithm log[·] on (Frac R)^×](fontaine-logarithm.md), and $C_{\mathrm{cris}} = \operatorname{Frac} B_{\mathrm{cris}} \subset B_{\mathrm{dR}}$ with $B_{\mathrm{cris}}$ as in [The element t lies in A_cris, and the ring B_cris](t-in-a-cris.md). Then $u$ is transcendental over $C_{\mathrm{cris}}$; in particular $B_{\mathrm{cris}}[u] \subset B_{\mathrm{dR}}$ is a polynomial ring in $u$ over $B_{\mathrm{cris}}$.

## Remarks

See also on main: [`log (p̃)` is transcendental over `B_cris`](../../../fontaine-s-crystalline-and-semistable-period-rin/transcendental-log-ptilde-b-cris.md).

See also on main: [`B_st` is a polynomial ring over `B_cris`](../../../fontaine-s-crystalline-and-semistable-period-rin/b-cris-polynomial-equiv.md).

## Depends on

- [Fontaine's logarithm log[·] on (Frac R)^×](fontaine-logarithm.md)
- [The element t lies in A_cris, and the ring B_cris](t-in-a-cris.md)

## Proof depends on

- [The element u does not lie in the fraction field of B_cris](u-is-not-in-c-cris.md).
- For $g \in G_{K_0}$, $g(u) = u + \eta(g)t$ with $\eta(g) \in \mathbb{Z}_p$ (7.17): $g(\varpi)/\varpi$ has $0$-th component $1$, as $-p$ is fixed, so it lies in $\varepsilon^{\mathbb{Z}_p}$ ([The element ε of R and the cyclotomic character](../ring-r-and-b-dr/the-element-epsilon.md)); then apply the $G$-compatibility and additivity of [Fontaine's logarithm log[·] on (Frac R)^×](fontaine-logarithm.md) and $\log[\varepsilon^\lambda] = \lambda t$ ([The element t = log[ε] of B_dR^+](../ring-r-and-b-dr/the-element-t.md)). Fontaine–Ouyang call $\eta$ a character to $\mathbb{Z}_p^\times$; it is a $\mathbb{Z}_p$-valued $1$-cocycle, which does not affect the argument.
- $C_{\mathrm{cris}}$ is stable under $G_{K_0}$ ([The element t lies in A_cris, and the ring B_cris](t-in-a-cris.md)), so comparing the minimal polynomial of $u$ with its $g$-conjugate gives $g(c_{d-1}) + d\eta(g)t = c_{d-1}$, and $c = c_{d-1} + du$ is $G_{K_0}$-invariant.
- [de Rham representations](../../de-rham-representations.md), applied to $K_0$, for $B_{\mathrm{dR}}^{G_{K_0}} = K_0 \subset B_{\mathrm{cris}}$ (for $K_0$ finite over $\mathbb{Q}_p$ this is [`B_dR ^ Gal(ℚ̄_p/K) = K`](../../../fontaine-s-map-and-de-rham-period-rings/fixed-points-b-de-rham-eq-range.md)); hence $u = d^{-1}(c - c_{d-1}) \in C_{\mathrm{cris}}$, a contradiction.

## Expansion

The statement rests only on Fontaine–Ouyang's book draft, cited below as context; it would be settled by Fontaine, *Le corps des périodes p-adiques*, Astérisque 223, Exposé II, §4.3.3 (as cited on main), of which no readable copy is written on main.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26), archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>: §7.1.4, (7.17) and Proposition 7.14 (p. 161), proof of Proposition 7.14 (p. 162); §6.2.4, Proposition 6.26 (p. 145).
