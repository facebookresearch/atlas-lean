# Injectivity of K ⊗_{K_0} B_cris → B_dR and the Galois invariants of B_cris

Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang with $K_0 = W(k)[1/p]$, let $K \subset B_{\mathrm{dR}}^+$ through [The algebraic closure of K inside B_dR^+](../ring-r-and-b-dr/bar-k-in-b-dr-plus.md), and let $B_{\mathrm{cris}} \subset B_{\mathrm{dR}}$ be as in [The element t lies in A_cris, and the ring B_cris](t-in-a-cris.md). Then:

1. the map $\iota \colon K \otimes_{K_0} B_{\mathrm{cris}} \to B_{\mathrm{dR}}$, $\lambda \otimes x \mapsto \lambda x$, is injective;
2. $B_{\mathrm{cris}}^{G_K} = K_0$.

## Depends on

- [The element t lies in A_cris, and the ring B_cris](t-in-a-cris.md)
- [The algebraic closure of K inside B_dR^+](../ring-r-and-b-dr/bar-k-in-b-dr-plus.md)

## Proof depends on

- [Injectivity of O_K ⊗_W A_cris → B_dR^+](o-k-tensor-a-cris-into-b-dr-plus.md), for (1): $K \otimes_{K_0} B_{\mathrm{cris}} = (\mathcal{O}_K \otimes_W A_{\mathrm{cris}})[1/p, 1/t]$, since $\mathcal{O}_K$ is free of finite rank over $W$, and a localization of an injective map is injective.
- [de Rham representations](../../de-rham-representations.md), for $B_{\mathrm{dR}}^{G_K} = K$ (for $K$ finite over $\mathbb{Q}_p$ this is [`B_dR ^ Gal(ℚ̄_p/K) = K`](../../../fontaine-s-map-and-de-rham-period-rings/fixed-points-b-de-rham-eq-range.md)).
- [The residue section in Fontaine's ring](../ring-r-and-b-dr/residue-section-in-fontaines-ring.md), for (2): $W(k) \subset W(R)$ through $k \subset \bar k \subset R$, so $K_0 \subset L := B_{\mathrm{cris}}^{G_K}$; as $G_K$ acts trivially on $K$, $(K \otimes_{K_0} B_{\mathrm{cris}})^{G_K} = K \otimes_{K_0} L$, which (1) embeds in $B_{\mathrm{dR}}^{G_K} = K$, so $\dim_{K_0} L = 1$.

## Remarks

- See also on main: [Fontaine's ring `B_cris^+ = A_cris(1/p)` inside `B_dR`](../../../fontaine-s-crystalline-and-semistable-period-rin/b-cris-plus.md).
- See also on main: [The embedding `B_cris^+ → B_dR`](../../../fontaine-s-crystalline-and-semistable-period-rin/to-bde-rham.md).

## Sources

- O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (preliminary version, June 24, 2009), <https://math.stanford.edu/~conrad/papers/notes.pdf>: §9.1, Theorem 9.1.5 (the injectivity of $K \otimes_{K_0} B_{\mathrm{cris}} \to B_{\mathrm{dR}}$, with a remark on its proof) and the deduction of $B_{\mathrm{cris}}^{G_K} = K_0$ from it, from $K_0 \subset B_{\mathrm{cris}}^{G_K} \subset B_{\mathrm{dR}}^{G_K} = K$ (p. 131).
- For comparison, J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26), archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>: §7.1.2, Proposition 7.8 with its proof (p. 156); §6.2.4, Proposition 6.26 (p. 145).
