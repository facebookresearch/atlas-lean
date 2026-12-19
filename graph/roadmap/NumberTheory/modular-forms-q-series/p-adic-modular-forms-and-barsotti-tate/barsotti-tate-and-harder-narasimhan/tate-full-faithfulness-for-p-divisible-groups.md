# Tate's full-faithfulness theorem for p-divisible groups

For a complete discrete valuation ring $\mathcal{O}_K$ of mixed characteristic $(0, p)$ with fraction field $K$, the generic-fiber Tate-module functor $\mathcal{G} \mapsto T_p(\mathcal{G})$ from $p$-divisible groups over $\mathcal{O}_K$ to continuous $\mathbb{Z}_p[G_K]$-modules is fully faithful.

**Theorem (Tate, 1967, Theorem 4 — Full faithfulness of the generic fiber).** Let $K$ be a complete discretely valued field of characteristic $0$ with ring of integers $\mathcal{O}_K$ and perfect residue field $k$ of characteristic $p > 0$ (or more generally, any $p$-adic field). For every pair of $p$-divisible (Barsotti–Tate) groups $\mathcal{G}, \mathcal{H}$ over $\mathcal{O}_K$:

1. (**Generic-fiber full faithfulness**) The restriction functor $\mathcal{G} \mapsto \mathcal{G}_K$ from $p$-divisible groups over $\mathcal{O}_K$ to $p$-divisible groups over $K$ is fully faithful:

$$
\operatorname{Hom}_{\mathcal{O}_K}(\mathcal{G}, \mathcal{H}) \xrightarrow{\;\sim\;} \operatorname{Hom}_K(\mathcal{G}_K, \mathcal{H}_K) \xrightarrow{\;\sim\;} \operatorname{Hom}_{\mathbb{Z}_p[G_K]}\bigl(T_p(\mathcal{G}),\, T_p(\mathcal{H})\bigr),
$$

where $T_p(\mathcal{G}) = \varprojlim_n G_n(\overline{K})$ is the $p$-adic Tate module of $\mathcal{G}_K$.

2. (**Prolongation of finite flat subgroups**) For any finite $G_K$-stable subgroup scheme $H_K \subset \mathcal{G}_K$ of the generic fiber of a $p$-divisible group over $\mathcal{O}_K$, its schematic closure $H \subset \mathcal{G}$ is the unique closed finite locally free subgroup scheme over $\mathcal{O}_K$ with generic fiber $H_K$.

## Expansion

Tate's 1967 proof initiated $p$-adic Hodge theory by proving the Hodge–Tate decomposition for $p$-divisible groups over $\mathcal{O}_K$. A formalizable expansion requires:

- Raynaud's theorem on prolongation of finite flat group schemes over $\mathcal{O}_K$ (when $e < p - 1$, generic fiber is fully faithful even on finite flat group schemes; in general, uniqueness of Zariski-closure prolongation inside a $p$-divisible group);
- Tate's theorem on the Galois cohomology of $\mathbb{C}_p(i)$ ([Tate–Sen theorem](../../../algebraic-number-theory/galois-representations/fontaine-period-rings/p-adic-hodge-theory/tate-sen-theorem.md)) and the [Hodge–Tate sequence of a p-divisible group](../../../algebraic-number-theory/galois-representations/fontaine-period-rings/p-adic-hodge-theory/hodge-tate-sequence-of-p-divisible-groups.md);
- Tate's discriminant/different calculation on $\mathcal{G}[p^n]$ over the cyclotomic tower $\mathcal{O}_{K_\infty}$ establishing the isomorphism on $\operatorname{Hom}$ (Tate 1967, §4, Theorem 4).

## Depends on

- [Connected–étale exact sequence for finite flat group schemes](connected-etale-exact-sequence.md)
- [p-divisible group](../../../../AlgebraicGeometry/abelian-varieties/deformations-and-p-divisible-groups/p-divisible-group.md)
- [Hodge–Tate sequence of a p-divisible group](../../../algebraic-number-theory/galois-representations/fontaine-period-rings/p-adic-hodge-theory/hodge-tate-sequence-of-p-divisible-groups.md)

## Proof depends on

- [Connected–étale exact sequence for finite flat group schemes](connected-etale-exact-sequence.md)
- [Hodge–Tate sequence of a p-divisible group](../../../algebraic-number-theory/galois-representations/fontaine-period-rings/p-adic-hodge-theory/hodge-tate-sequence-of-p-divisible-groups.md)
- [p-divisible groups over the ring of integers of C](../../../algebraic-number-theory/galois-representations/fontaine-period-rings/p-adic-hodge-theory/p-divisible-groups-over-o-c.md)

## Sources

- John T. Tate, *$p$-divisible groups*, in *Proceedings of a Conference on Local Fields (Driebergen, 1966)*, Springer, 1967, §4, Theorem 4, pp. 180–183, <https://doi.org/10.1007/978-3-642-87942-5_12>.
- Michel Raynaud, *Schémas en groupes de type $(p, \dots, p)$*, Bulletin de la Société Mathématique de France 102 (1974), 241–280, <https://doi.org/10.24033/bsmf.1779>.
