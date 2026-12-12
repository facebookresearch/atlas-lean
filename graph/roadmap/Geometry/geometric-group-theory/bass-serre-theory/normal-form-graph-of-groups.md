# Higgins–Serre normal form theorem for graphs of groups

Every reduced $\mathcal{G}$-path of length $n \ge 0$ in a graph of groups $(\mathcal{G}, Y)$ evaluates to a nontrivial element of $F(\mathcal{G}, Y)$; in particular, every vertex group $G_v$ injects into $\pi_1(\mathcal{G}, Y, T)$, and choosing coset transversals gives unique normal forms for all elements of $\pi_1(\mathcal{G}, Y, v_0)$.

**Theorem (Higgins–Serre Normal Form Theorem — Serre, Ch. I, §5.2, Theorem 11; Higgins, 1976).** Let $(\mathcal{G}, Y)$ be a graph of groups over a connected Serre graph $Y$, and for each oriented edge $e \in E(Y)$ choose a left-coset transversal $S_e \subseteq G_{o(e)}$ for the subgroup $\alpha_{\bar{e}}(G_e) \le G_{o(e)}$ containing $1 \in S_e$.

1. (**Non-triviality of reduced paths.**) If $(g_0, e_1, g_1, \dots, e_n, g_n)$ is any **reduced** $\mathcal{G}$-path (either $n = 0$ with $g_0 \ne 1$, or $n \ge 1$ with $g_i \notin \alpha_{e_i}(G_{e_i})$ whenever $e_{i+1} = \bar{e}_i$), then its evaluation $|g_0, e_1, g_1, \dots, e_n, g_n| \ne 1$ in $F(\mathcal{G}, Y)$.
2. (**Faithfulness of vertex groups.**) For every $v \in V(Y)$ and every spanning tree $T \subseteq Y$, the canonical homomorphism $G_v \to \pi_1(\mathcal{G}, Y, T)$ is injective.
3. (**Unique normal form.**) Every **nontrivial** element $w \in \pi_1(\mathcal{G}, Y, v_0) \setminus \{1\}$ is represented by a **unique** reduced closed $\mathcal{G}$-path $(s_0, e_1, s_1, \dots, e_n, g_n)$ at $v_0$ ($n \ge 0$) such that $s_i \in S_{e_{i+1}}$ for every $0 \le i < n$ (with $s_i \ne 1$ whenever $e_{i+1} = \bar{e}_i$), and $g_n \in G_{v_0}$ (with $g_0 \ne 1$ when $n = 0$); the identity $1 \in \pi_1(\mathcal{G}, Y, v_0)$ is represented uniquely by the trivial length-$0$ path $(1)$.

**Proof outline.** Following Higgins (1976) / Serre (Theorem 11), construct the set $W$ of all formal normal-form $\mathcal{G}$-paths (with arbitrary start and end vertices in $Y$) and verify via van der Waerden's trick that the generators $g \in G_v$ and $e \in E(Y)$ act on the left on $W$ by well-defined partial bijections extending to a group action of $F(\mathcal{G}, Y)$ on $W$ (after fixing a basepoint or via the fundamental groupoid). Applying a reduced path $(g_0, e_1, \dots, e_n, g_n)$ from $v_0$ to $v_n$ to the trivial length-$0$ path $(1)$ at $v_n$ produces a normal-form path from $v_0$ to $v_n$ of the same edge length $n$, proving $|g_0, e_1, \dots, e_n, g_n| \ne 1$, vertex-group injectivity, and uniqueness of the normal form.

## Background

- [Britton's lemma for HNN extensions](../../../GroupTheory/free-groups/free-products/brittons-lemma.md): the single-loop specialization of this theorem.

## Depends on

- [Fundamental group of a graph of groups](fundamental-group-of-graph-of-groups.md)
- [Path group and reduced paths of a graph of groups](path-group-of-graph-of-groups.md)

## Proof depends on

- [Path group and reduced paths of a graph of groups](path-group-of-graph-of-groups.md)
- [Independence of spanning tree and basepoint for the fundamental group of a graph of groups](fundamental-group-tree-basepoint-independence.md)

## Sources

- Jean-Pierre Serre, *Trees*, Springer Monographs in Mathematics, Springer, 2003, [DOI 10.1007/978-3-642-61856-7](https://doi.org/10.1007/978-3-642-61856-7), Chapter I, Section 5.2, Theorem 11.
- Philip J. Higgins, *The fundamental groupoid of a graph of groups*, Journal of the London Mathematical Society (2) 13 (1976), 145–149, [DOI 10.1112/jlms/s2-13.1.145](https://doi.org/10.1112/jlms/s2-13.1.145).
