# The thick building associated with a Tits system (BN-pair)

Every Tits system $(G, B, N, S)$ with $S$ finite canonically determines a thick Tits building $\Delta(G, B)$ of type $(W, S)$ whose simplices are the cosets of proper standard parabolic subgroups $g P_J$ ($J \subsetneq S$), on which $G$ acts strongly transitively; conversely, any group acting strongly transitively on a thick building of finite rank yields a Tits system.

**Theorem (Tits — Abramenko–Brown, Theorems 6.56 and 6.58).**

1. (**Building from a BN-pair.**) Let $(G, B, N, S)$ be a Tits system with $S$ finite. Let $\Delta = \Delta(G, B)$ be the simplicial complex whose simplices are the left cosets $g P_J$ ($g \in G$, $J \subsetneq S$), ordered by reverse inclusion ($g P_J \le h P_K \iff g P_J \supseteq h P_K$), and whose fundamental apartment $\Sigma_0$ consists of the simplices $w P_J$ ($w \in W$, $J \subsetneq S$) with apartment system $\mathcal{A} = \{g \Sigma_0 : g \in G\}$. Then $\Delta(G, B)$ is a **thick** Tits building of Coxeter type $(W, S)$ whose chambers are the cosets $g B$, on which $G$ acts by type-preserving automorphisms **strongly transitively** (transitively on pairs $(C, \Sigma)$ consisting of a chamber $C$ in an apartment $\Sigma$), with $B = \operatorname{Stab}_G(C_0)$ and $N \le \operatorname{Stab}_G(\Sigma_0)$.
2. (**BN-pair from a strongly transitive action.**) Conversely, if a group $G$ acts by type-preserving automorphisms and strongly transitively on a thick building $\Delta$ of finite Coxeter type $(W, S)$, then fixing a fundamental chamber $C_0$ in a fundamental apartment $\Sigma_0$, setting $B = \operatorname{Stab}_G(C_0)$ and $N = \operatorname{Stab}_G(\Sigma_0)$ defines a Tits system $(G, B, N, S)$ whose associated building $\Delta(G, B)$ is $G$-equivariantly isomorphic to $\Delta$.

For example, $G = \mathrm{GL}_n(k)$ (for a field $k$) with $B$ upper triangular and $N$ monomial matrices yields the spherical building of flags in $k^n$ of type $A_{n-1}$, while $G = \mathrm{SL}_2(\mathbb{Q}_p)$ with Iwahori subgroup $B$ yields the $(p+1)$-regular Bruhat–Tits tree of affine type $\widetilde{A}_1$.

**Proof outline.** For (1), the parabolic classification identifies $\Sigma_0$ with the Coxeter complex $\Sigma_{\mathrm{Cox}}(W, S)$ via $w P_J \mapsto w W_J$ (giving (B0)). Given two chambers $g_1 B, g_2 B$, writing $g_1^{-1} g_2 = b_1 w b_2 \in B w B$ via the Bruhat decomposition shows both $g_1 B$ and $g_2 B$ lie in the apartment $g_1 b_1 \Sigma_0$ (giving (B1)). Strong transitivity and the retraction onto $\Sigma_0$ establish (B2), while (BN4) ($s B s^{-1} \not\subseteq B$) forces each panel $P_{\{s\}}$ to contain at least three chambers $B, sB, b s B$ (thickness). For (2), strong transitivity produces $G = \langle B, N \rangle$ and the Bruhat length relations (BN1)–(BN3) from the $W$-distance gallery axioms, while thickness yields (BN4).

## Depends on

- [Tits buildings and apartments](tits-building-and-apartments.md)
- [Tits systems (BN-pairs) and the Bruhat decomposition](tits-system-bn-pair-and-bruhat-decomposition.md)
- [Group action](../../../../GroupTheory/permutation-groups/group-actions/group-action.md)

## Proof depends on

- [Tits systems (BN-pairs) and the Bruhat decomposition](tits-system-bn-pair-and-bruhat-decomposition.md)
- [Tits buildings and apartments](tits-building-and-apartments.md)

## Sources

- Jacques Tits, *Buildings of Spherical Type and Finite BN-Pairs*, Lecture Notes in Mathematics 386, Springer, 1974, [DOI 10.1007/978-3-540-38349-9](https://doi.org/10.1007/978-3-540-38349-9), Section 3.2.
- Peter Abramenko and Kenneth S. Brown, *Buildings: Theory and Applications*, Graduate Texts in Mathematics 248, Springer, 2008, [DOI 10.1007/978-0-387-78835-7](https://doi.org/10.1007/978-0-387-78835-7), Chapter 6, Theorems 6.56 and 6.58.
