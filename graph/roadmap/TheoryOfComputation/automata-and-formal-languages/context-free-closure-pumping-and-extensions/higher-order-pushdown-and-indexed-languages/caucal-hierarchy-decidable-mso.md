# Caucal's theorem on the pushdown hierarchy

Starting from finite trees and alternately applying inverse rational mappings and unfoldings yields a hierarchy of infinite graphs and trees, and every structure in it has a decidable monadic second-order theory.

**Theorem (Caucal, 2002).** Fix finite label alphabets. A *rooted graph* $(G, r)$ is a set $V$ of vertices with a root $r \in V$ and finitely many binary edge relations $\xrightarrow{a}$, one for each label $a$ of a finite alphabet $A$; it is a *tree* if every vertex is reached from $r$ by exactly one directed path. Its monadic second-order (MSO) theory is the set of MSO sentences true in the structure $(V, (\xrightarrow{a})_{a \in A}, r)$, with first-order and set variables over $V$ and the root as a constant.

- *Inverse rational mapping.* Let $\bar A = \{\bar a : a \in A\}$ be formal inverse letters, where reading $\bar a$ traverses an $a$-edge backwards. A map $h$ assigning to each letter $b$ of a finite alphabet $B$ a regular language $h(b) \subseteq (A \cup \bar A)^{\ast}$ defines $h^{-1}(G, r)$: the rooted graph with the same vertex set and root, and with an edge $u \xrightarrow{b} v$ exactly when $G$ has a path from $u$ to $v$ whose label (with inverse letters for backward steps) lies in $h(b)$.
- *Unfolding.* $\mathrm{Unf}(G, r)$ is the tree whose vertices are the directed paths of $G$ starting at $r$, with root the empty path, and with an edge $\pi \xrightarrow{a} \pi'$ when $\pi'$ extends $\pi$ by one $a$-edge.

Let $\mathrm{Tree}_0$ be the class of finite rooted trees, and for $n \ge 0$ let $\mathrm{Graph}_n$ be the class of rooted graphs $h^{-1}(T)$ with $T \in \mathrm{Tree}_n$ and $h$ an inverse rational mapping, and $\mathrm{Tree}_{n+1}$ the class of unfoldings $\mathrm{Unf}(G)$ with $G \in \mathrm{Graph}_n$. Then for every $n \ge 0$, every structure in $\mathrm{Tree}_n \cup \mathrm{Graph}_n$ has a decidable MSO theory. Moreover the decision is uniform: there is an algorithm that, given $n$, a finite tree $T_0$, a sequence $h_0, \dots, h_n$ of inverse rational mappings (each regular language given by a finite automaton) describing $G_n$ by $G_0 = h_0^{-1}(T_0)$ and $G_{k+1} = h_{k+1}^{-1}(\mathrm{Unf}(G_k))$, and an MSO sentence $\varphi$, decides whether $G_n \models \varphi$; the same holds for the trees $\mathrm{Unf}(G_k)$.

## Expansion

The proof is an induction on $n$ that alternates two preservation results, each effective. Finite structures have decidable MSO theories. An inverse rational mapping is an MSO-interpretation with the same domain and the same root: the edge relation $u \xrightarrow{b} v$ of $h^{-1}(G, r)$ is defined in $G$ by an MSO formula expressing that a finite automaton for $h(b)$ has a run along some path from $u$ to $v$: for every tuple of vertex sets, one per automaton state, that contains $u$ in the set of the initial state and is closed under the moves of the automaton along edges (forward for letters $a$, backward for letters $\bar a$), the vertex $v$ lies in the set of some final state. Hence an MSO sentence about $h^{-1}(G, r)$ translates effectively into one about $(G, r)$. Unfolding preserves decidability of MSO theories by the Muchnik–Walukiewicz theorem: the MSO theory of $\mathrm{Unf}(G, r)$ reduces effectively to the MSO theory of $(G, r)$, the root being part of the structure; here it is essential that unfolding starts from the designated root, which inverse rational mappings keep. Alternating the two steps $n$ times from a finite tree gives the theorem.

Presentations of the hierarchy differ in inessential conventions (indexing, and whether isolated vertices are kept). In the presentation above, $\mathrm{Graph}_0$ already contains every finite rooted graph: take a finite tree with root $r$ and one leaf $v_i$ below $r$ for each other vertex, with distinct labels $e_i$, and let $h(b)$ be the finite set of words $\bar e_i e_j$, $e_j$, $\bar e_i$, $\bar e_i e_i$ or $e_1 \bar e_1$ (paths between two leaves, from the root to a leaf, from a leaf to the root, and loops) matching the $b$-edges of the desired graph (for a one-vertex graph, the empty word yields a loop). Keeping all vertices and the root under inverse rational mappings guarantees that the next unfolding starts from a designated vertex.

Key unstated prerequisites needed before this node is ready for formalization:

- MSO-interpretations with unchanged domain, and the definability of "a path from $u$ to $v$ labelled in a regular language" by an MSO formula
- The Muchnik–Walukiewicz theorem: the MSO theory of the unfolding of a rooted graph from its root reduces effectively to the MSO theory of the rooted graph (the tree-iteration construction)
- Effective induction along the hierarchy, with each structure given by its finite description

## Depends on

- [Rabin's tree theorem](../../../omega-automata-and-games/automata-on-infinite-trees/rabin-s-tree-theorem.md)

## Proof depends on

- [Rabin's tree theorem](../../../omega-automata-and-games/automata-on-infinite-trees/rabin-s-tree-theorem.md)

## Sources

- D. Caucal, "On infinite terms having a decidable monadic theory", in *Mathematical Foundations of Computer Science 2002* (MFCS 2002), Lecture Notes in Computer Science 2420, Springer, 165–176, [https://doi.org/10.1007/3-540-45687-2_13](https://doi.org/10.1007/3-540-45687-2_13) (definition of the hierarchy by unfoldings and inverse rational mappings, and the main decidability theorem).
- I. Walukiewicz, "Monadic second-order logic on tree-like structures", *Theoretical Computer Science* 275(1-2) (2002), 311–346, [https://doi.org/10.1016/S0304-3975(01)00185-2](https://doi.org/10.1016/S0304-3975(01)00185-2) (main theorem: MSO theories of tree-like structures reduce to those of the base structure, used for the unfolding step).
- B. Courcelle and I. Walukiewicz, "Monadic second-order logic, graph coverings and unfoldings of transition systems", *Annals of Pure and Applied Logic* 92(1) (1998), 35–62, [https://doi.org/10.1016/S0168-0072(97)00048-1](https://doi.org/10.1016/S0168-0072(97)00048-1) (MSO-definability of unfoldings in the tree-iteration, as used for the unfolding step).
