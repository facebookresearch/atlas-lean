# Injectivity of O_K ⊗_W A_cris → B_dR^+

This node is still to be broken down. Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang with residue field $k$, $W = W(k)$, $\mathcal{O}_K \subset B_{\mathrm{dR}}^+$ through [The algebraic closure of K inside B_dR^+](../ring-r-and-b-dr/bar-k-in-b-dr-plus.md), and $A_{\mathrm{cris}} \subset B_{\mathrm{dR}}^+$ as in [The ring A_cris and its embedding in B_dR^+](a-cris.md). The map $\mathcal{O}_K \otimes_W A_{\mathrm{cris}} \to B_{\mathrm{dR}}^+$, $\lambda \otimes x \mapsto \lambda x$, is injective.

See also: [`A_cris` inside `B_dR^+`](../../../fontaine-s-crystalline-period-ring/a-cris.md) and [The embedding `B_cris^+ → B_dR`](../../../fontaine-s-crystalline-and-semistable-period-rin/to-bde-rham.md).

## Depends on

- [The ring A_cris and its embedding in B_dR^+](a-cris.md)
- [The algebraic closure of K inside B_dR^+](../ring-r-and-b-dr/bar-k-in-b-dr-plus.md)

## Expansion

- Establish that $K/K_0$ in the target setup is finite and totally ramified. For a uniformizer $\pi_K$, establish the unique expansions $\sum_{n\ge 0}\pi_K^n[x_n]$ with $x_n\in R$ in the integral tensor ring $W_{\mathcal O_K}(R)=\mathcal O_K\otimes_W W(R)$. Give the formula for $\theta$ on these expansions, show that its kernel is principal, and prove $\bigcap_{n\ge 1}(\ker\theta)^n=0$. The existing algebraic-closure embedding supplies $K\subseteq B_{\mathrm{dR}}^+$; Remark 6.18 gives the localized construction, which must be related to these integral assertions.
- Prove that the series ring $S_K=W_{\mathcal O_K}(R)[[\xi/p]]$ inside $B_{\mathrm{dR}}^+$ is separated and complete for its intrinsic $p$-adic topology, equivalently its $\pi_K$-adic topology. This requires the ramified analogue of the argument in Lemma 7.2, whose statement concerns $W(R)$.
- The uncompleted base-change lemma records the inclusion into $W_{\mathcal O_K}(R)[\xi/p]$, and the completion comparison identifies the two inverse limits defining $A_{\mathrm{cris},\mathcal O_K}$. Record that $\mathcal O_K$ is finite free, hence flat, over $W$. Use finite freeness to identify $A_{\mathrm{cris},\mathcal O_K}$ with $\mathcal O_K\otimes_W A_{\mathrm{cris}}$, and relate the polynomial inclusion to the inclusion into $S_K$.
- Prove injectivity on completion to obtain $A_{\mathrm{cris},\mathcal O_K}\subseteq S_K\subseteq B_{\mathrm{dR},K}^+$, and identify $B_{\mathrm{dR},K}^+$ with $B_{\mathrm{dR}}^+$ compatibly with the coefficient maps. The comparison of the $p$-adic and $\pi_K$-adic inverse limits alone does not imply injectivity.

## Proof depends on

- [The uncompleted crystalline ring after ramified base change](ramified-divided-power-inclusion.md)
- [The p-adic and uniformizer-adic crystalline completions agree](ramified-crystalline-completion-topologies.md)

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26), archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>: §7.1.2, proof of Proposition 7.8 (p. 156); §7.1.1, Lemma 7.2 (p. 154); §6.2.2, Remark 6.18 (pp. 142–143).
