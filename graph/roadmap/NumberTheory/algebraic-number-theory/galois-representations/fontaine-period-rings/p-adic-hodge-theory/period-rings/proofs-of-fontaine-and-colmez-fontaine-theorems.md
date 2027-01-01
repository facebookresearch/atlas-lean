# Fontaine–Ouyang's proof that weakly admissible implies admissible

This node is still to be broken down. It covers Fontaine–Ouyang's Chapter 9 proof of the two halves of [weakly admissible implies admissible](../colmez-fontaine-theorem.md): Proposition B1 (Fontaine: for $V$ semistable, $D_{\mathrm{st}}(V)$ is weakly admissible and $V \cong V_{\mathrm{st}}(D_{\mathrm{st}}(V))$) and Proposition B2 (Colmez–Fontaine: for $D$ weakly admissible, $\dim_{\mathbb{Q}_p} V_{\mathrm{st}}(D) = \dim_{K_0} D$), for $K$ a $p$-adic field in the sense of Fontaine–Ouyang with perfect residue field $k$ and $K_0 = W(k)[1/p]$. The two theorems are stated on that page and are not part of this node. Fontaine–Ouyang prove Theorem A (de Rham implies potentially semistable; see the [p-adic monodromy theorem](../p-adic-monodromy-theorem.md)) in parallel, as "Case A"; its steps are listed only where Case B shares them.

## Depends on

- [Semistable and potentially semistable representations](../semistable-representations.md)
- [Weakly admissible filtered (φ, N)-modules](../weakly-admissible-filtered-phi-n-modules.md)

## Proof depends on

- [A lattice characterization of admissibility in weight zero](a-lattice-characterization-of-admissibility-in-weight-zero.md), for Lemma 9.2

## Expansion

Lemma 9.2 (an admissible filtered $(\varphi, N)$-module with trivial filtration is pure of slope $0$, with $N = 0$) has a page: [Slope-shifting monodromy on a trivially filtered module](slope-shifting-monodromy-on-a-trivially-filtered-module.md).
A good expansion also states and links:

- §9.1.1: Proposition 9.3 (unramified $p$-adic representations of $G_K$ are crystalline, and $D_{\mathrm{st}}$ is an equivalence onto admissible modules with trivial filtration, that is, étale $\varphi$-modules over $K_0$), proved through [Fontaine's equivalence for étale φ-modules](fontaine-etale-phi-module-equivalence.md) with $E = k$
- §9.1.2: Tate twists $D\langle i \rangle$ (Definition 9.4, Lemma 9.5); Proposition 9.6 (de Rham and semistable can be tested on $I_K$), which uses Proposition 3.32 for $\hat K^{\mathrm{ur}}$- and $P_0$-semilinear representations of $G_k$; Proposition 9.7 (finite inertia image)
- §9.1.3–9.1.5: Theorem 9.8 (admissible modules of dimension $1$), Proposition 9.10 and Theorem 9.11 (crystalline characters), Lemma 9.12, Theorem 9.14, Theorem 9.18 (dimension $2$)
- §9.2.1: the proof of Proposition B1; §9.2.2: Lemma 9.19 and Proposition 9.20 (for $D$ admissible of dimension $h$, $V = V_{\mathrm{st}}(D)$ is semistable of dimension $\le h$ and $D_{\mathrm{st}}(V) \subseteq D$ is a subobject), with Remark 9.21, reducing Proposition B2 to $\dim_{\mathbb{Q}_p} V_{\mathrm{st}}(D) \ge \dim_{K_0} D$
- §9.2.3: the outline, an induction on the Hodge polygon with Step 1 (trivial filtration), Step 2 (Propositions 2A and 2B: reduction to irreducible objects), Step 3 (reduction to $t_H = 0$), Step 4 (the case $t_H = 0$)
- §9.3.2: the fundamental complex of $D$, Proposition 9.31, Proposition 9.32 and the proof of Proposition 2B (exactness in short exact sequences of admissible modules), which uses the splitting of $\varphi$-isocrystals from the [Dieudonné–Manin classification](dieudonne-manin-classification.md) (Corollary 8.26)
- §9.4.1: $\mathbb{Q}_{p^r}$-representations and filtered $(\varphi^r, N)$-modules (Definitions 9.33, 9.34, 9.36, 9.37, Propositions 9.35, 9.39, 9.41, 9.42) and the $t_H$ of the Lubin–Tate representation (Example 9.43), from [Lubin–Tate elements in B_cris^+](lubin-tate-elements.md)
- §9.4.2: reduced dimension (Definition 9.46) and Proposition 9.47 (Proposition B2 in reduced dimension $\le h$ follows from the case $t_H = 0$), leading to Proposition 3B
- §9.5.1: Proposition 9.48, a reformulation of [Colmez's Fundamental Lemma](colmez-fundamental-lemma.md) for $B_2(-1) \otimes_{\mathbb{Q}_p} V$, and Proposition 9.49 on sub-$B_{\mathrm{dR}}^+$-modules of $B_{\mathrm{dR}}^+ \otimes V_1(-1)$
- §9.5.2: the induction on the Hodge polygon ending the proof, with Lemma 9.50 (no $G_K$-equivariant $\mathbb{Q}_p$-linear section of $B_2 \to C$; it uses $H^1(G_K, C(i)) = 0$ for $i \ne 0$ from the [Tate–Sen theorem](../tate-sen-theorem.md)), Definition 9.51 ($B_{\mathrm{dR}}^+$-representations), Lemmas 9.53 and 9.54
- Case A only: Proposition A, §9.3.1 (Definitions 9.22–9.23, Lemma 9.24, Propositions 9.25–9.26, Theorem 9.27 for $K$ finite over $\mathbb{Q}_p$, Theorem 9.28 ($H^1_g = H^1_{\mathrm{st}}$, Hyodo), Lemma 9.29, Corollary 9.30) and Proposition 2A, which Fontaine–Ouyang prove only for finite $k$, and Propositions 9.45 and 3A

The statement rests only on Fontaine–Ouyang's book draft, cited below as context; it would be settled by P. Colmez and J.-M. Fontaine, "Construction des représentations p-adiques semi-stables", Invent. Math. 140 (2000), 1–43 (locator to be checked).

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26), archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>: table of contents of Chapter 9 (§9.1, p. 217; §9.2, p. 226; §9.2.2, p. 229; §9.2.3, p. 231; §9.3, p. 232; §9.3.2, p. 237; §9.4, p. 241; §9.4.2, p. 245; §9.5, p. 247; §9.5.2, p. 250); Lemma 9.2, p. 217; Proposition 9.3, p. 218; Proposition 9.6 and its proof, pp. 219–220; Proposition 9.20 and Remark 9.21, p. 229; the outline, pp. 231–232; the remark on Proposition 2A at the start of §9.3.1, p. 232; Theorems 9.27–9.28, p. 235; the use of Corollary 8.26 in §9.3.2, p. 239; Example 9.43, p. 244; Propositions 9.45 and 9.47, pp. 245–246; Propositions 9.48–9.49, p. 248; the start of §9.5.2, p. 250; Lemma 9.50, p. 252; the Preface, where Fontaine–Ouyang refer to P. Colmez and J.-M. Fontaine, "Construction des représentations p-adiques semi-stables", Invent. Math. 140 (2000), 1–43.
