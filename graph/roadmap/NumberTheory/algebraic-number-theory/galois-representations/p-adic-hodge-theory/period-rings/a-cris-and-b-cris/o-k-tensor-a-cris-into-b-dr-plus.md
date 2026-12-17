# Injectivity of O_K ⊗_W A_cris → B_dR^+

This node is still to be broken down. Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang with residue field $k$, $W = W(k)$, $\mathcal{O}_K \subset B_{\mathrm{dR}}^+$ through [The algebraic closure of K inside B_dR^+](../ring-r-and-b-dr/bar-k-in-b-dr-plus.md), and $A_{\mathrm{cris}} \subset B_{\mathrm{dR}}^+$ as in [The ring A_cris and its embedding in B_dR^+](a-cris.md). The map $\mathcal{O}_K \otimes_W A_{\mathrm{cris}} \to B_{\mathrm{dR}}^+$, $\lambda \otimes x \mapsto \lambda x$, is injective.

See also: [`A_cris` inside `B_dR^+`](../../../fontaine-s-crystalline-period-ring/a-cris.md) and [The embedding `B_cris^+ → B_dR`](../../../fontaine-s-crystalline-and-semistable-period-rin/to-bde-rham.md).

## Depends on

- [The ring A_cris and its embedding in B_dR^+](a-cris.md)
- [The algebraic closure of K inside B_dR^+](../ring-r-and-b-dr/bar-k-in-b-dr-plus.md)

## Expansion

A good expansion states and links:

- $K/K_0$ is totally ramified; with $\pi_K$ a uniformizer, $W_{\mathcal{O}_K}(R) = \mathcal{O}_K \otimes_W W(R)$, its expansions $\sum \pi_K^n [x_n]$, $\theta$ on it with principal kernel, and $\bigcap_n (\ker \theta)^n = 0$ ([The algebraic closure of K inside B_dR^+](../ring-r-and-b-dr/bar-k-in-b-dr-plus.md), Remark 6.18 of Fontaine–Ouyang).
- The analogue of Lemma 7.2 for $S_K = W_{\mathcal{O}_K}(R)[[\xi/p]] \subset B_{\mathrm{dR}}^+$: it is $p$-adically (equivalently $\pi_K$-adically) separated and complete.
- Flatness of $\mathcal{O}_K$ over $W$, giving $\mathcal{O}_K \otimes_W A_{\mathrm{cris}}^0 \subset S_K$, and the identification of the completion $A_{\mathrm{cris},\mathcal{O}_K} = \varprojlim_n (\mathcal{O}_K \otimes_W A_{\mathrm{cris}}^0)/\pi_K^n$ with $\mathcal{O}_K \otimes_W A_{\mathrm{cris}}$, $\mathcal{O}_K$ being free of finite rank over $W$.
- The resulting injection $A_{\mathrm{cris},\mathcal{O}_K} \subset S_K \subset B^+_{\mathrm{dR},K} = B_{\mathrm{dR}}^+$.

The statement rests only on Fontaine–Ouyang's book draft, cited below as context. Brinon–Conrad state the injectivity of $K \otimes_{K_0} B_{\mathrm{cris}} \to B_{\mathrm{dR}}$ as Theorem 9.1.5 (p. 131), referring for its proof to J.-M. Fontaine, Ann. of Math. (2) 115 (1982), 529–577, Proposition 4.7, and note there that the injectivity proof in Fontaine's Exposé II, §§4.1.2–4.1.3, is incomplete when $e(K) > 1$.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26), archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>: §7.1.2, proof of Proposition 7.8 (p. 156); §7.1.1, Lemma 7.2 (p. 154); §6.2.2, Remark 6.18 (pp. 142–143).
