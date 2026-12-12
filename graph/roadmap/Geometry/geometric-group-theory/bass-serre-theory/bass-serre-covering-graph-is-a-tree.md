# The Bass–Serre universal covering graph is a tree

For every graph of groups $(\mathcal{G}, Y)$ and spanning tree $T \subseteq Y$, the Bass–Serre universal covering graph $\widetilde{X}(\mathcal{G}, Y, T)$ is a connected acyclic Serre graph — that is, a tree — on which $\pi_1(\mathcal{G}, Y, T)$ acts without inversions with quotient $Y$.

**Theorem (Serre, Ch. I, §5.3, Theorem 12).** Let $(\mathcal{G}, Y)$ be a graph of groups over a connected Serre graph $Y$ with spanning tree $T \subseteq Y$ and $G = \pi_1(\mathcal{G}, Y, T)$. Then the universal covering graph $\widetilde{X} = \widetilde{X}(\mathcal{G}, Y, T)$ is a **tree**.

**Proof.** For **connectivity**, let $\widetilde{T} \subseteq \widetilde{X}$ be the lift of the spanning tree $T$ consisting of vertices $(1 \cdot G_v, v)$ ($v \in V(Y)$) and edges $(1 \cdot \alpha_{\bar{e}}(G_e), e)$ ($e \in E(T)$). Since $g_e = 1$ for $e \in E(T)$, $\widetilde{T}$ is a connected subgraph of $\widetilde{X}$ isomorphic to $T$. Let $C$ be the connected component of $\widetilde{X}$ containing $\widetilde{T}$. For any generator $h \in G_v$, $h \cdot (1 \cdot G_v, v) = (1 \cdot G_v, v) \in \widetilde{T}$, so $h C = C$; for any edge $e \in E(Y)$, the edge $(1 \cdot \alpha_{\bar{e}}(G_e), e)$ joins $(1 \cdot G_{o(e)}, o(e)) \in \widetilde{T}$ to $(g_e G_{t(e)}, t(e)) = g_e \cdot (1 \cdot G_{t(e)}, t(e))$, so $g_e C = C$. Because $\{G_v\}_{v \in V(Y)}$ and $\{g_e\}_{e \in E(Y)}$ generate $G$, $G C = C$, and since $G \cdot \widetilde{T}$ covers all vertices of $\widetilde{X}$, $\widetilde{X} = C$ is connected.

For **acyclicity**, suppose a closed reduced path of length $n \ge 1$ exists in $\widetilde{X}$; after translating by $G$, we may assume it starts and ends at $(1 \cdot G_{v_0}, v_0)$ with consecutive edges $(h_i \alpha_{\bar{e}_i}(G_{e_i}), e_i)$ for $1 \le i \le n$. Writing $h_1 = r_0 \in G_{v_0}$, $h_{i+1} = h_i g_{e_i} r_i$ with $r_i \in G_{t(e_i)}$ for $1 \le i < n$, and letting $r_n \in G_{v_0}$ be the element determined by closure $(h_n g_{e_n} G_{v_0}, v_0) = (1 \cdot G_{v_0}, v_0)$ (so $h_n g_{e_n} r_n = 1$), the no-backtracking condition in $\widetilde{X}$ translates precisely into $r_i \notin \alpha_{e_i}(G_{e_i})$ whenever $e_{i+1} = \bar{e}_i$, while closure gives $r_0 g_{e_1} r_1 \cdots g_{e_n} r_n = 1$ in $G = \pi_1(\mathcal{G}, Y, T)$. By the isomorphism $\pi_1(\mathcal{G}, Y, v_0) \cong \pi_1(\mathcal{G}, Y, T)$, this yields a reduced closed $\mathcal{G}$-path of length $n \ge 1$ evaluating to $1$, contradicting the Higgins–Serre normal form theorem.

## Depends on

- [Bass–Serre universal covering graph of a graph of groups](bass-serre-covering-tree.md)
- [Serre graphs and inversion-free group actions on trees](serre-graph-and-inversion-free-action.md)

## Proof depends on

- [Bass–Serre universal covering graph of a graph of groups](bass-serre-covering-tree.md)
- [Higgins–Serre normal form theorem for graphs of groups](normal-form-graph-of-groups.md)
- [Independence of spanning tree and basepoint for the fundamental group of a graph of groups](fundamental-group-tree-basepoint-independence.md)
- [Orbit of a point under a group action](../../../GroupTheory/permutation-groups/group-actions/orbit.md)
- [Stabilizer of a point under a group action](../../../GroupTheory/permutation-groups/group-actions/stabilizer-group-action.md)

## Sources

- Jean-Pierre Serre, *Trees*, Springer Monographs in Mathematics, Springer, 2003, [DOI 10.1007/978-3-642-61856-7](https://doi.org/10.1007/978-3-642-61856-7), Chapter I, Section 5.3, Theorem 12.
