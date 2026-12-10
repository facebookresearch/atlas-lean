# k-paradoxical decomposition and the Tarski number of a group

A group $G$ admits a $k$-paradoxical decomposition if $k$ copies of $G$ are covered by translates of pairwise disjoint subsets of $G$; the Tarski number $T(G) \in \mathbb{Z}_{>0} \cup \{\infty\}$ is the infimum of the total number of pieces over all $2$-paradoxical decompositions of $G$.

**Definition.** Let $G$ be a group and let $k \ge 2$ be an integer.

1. $G$ admits a **$k$-paradoxical decomposition** with finite **translating sets** $S_i = \{g_{i,1}, \dots, g_{i,n_i}\} \subseteq G$ ($1 \le i \le k$, $n_i \ge 1$) if there exist pairwise disjoint subsets $\{P_{i,j} \subseteq G \mid 1 \le i \le k,\; 1 \le j \le n_i\}$ such that for every $1 \le i \le k$,

    $$
    G = \bigcup_{j=1}^{n_i} P_{i,j} g_{i,j}.
    $$

    A **$2$-paradoxical decomposition** (with $m = n_1$ and $n = n_2$ pieces) is a **paradoxical decomposition** of $G$.
2. The **Tarski number** of $G$ is the quantity $T(G) \in \mathbb{Z}_{>0} \cup \{\infty\}$ defined as the infimum of $m + n$ over all $2$-paradoxical decompositions $G = \bigcup_{i=1}^m P_i g_i = \bigcup_{j=1}^n Q_j h_j$ with pairwise disjoint pieces $P_1, \dots, P_m, Q_1, \dots, Q_n \subseteq G$ (taking $\inf \emptyset = \infty$ when $G$ admits no paradoxical decomposition). The page assumes this convention; Ershov–Golan–Sapir define the Tarski number only for non-amenable groups (Definition 1.1 and the paragraph after it).

## Depends on

- [Group](../../../../GroupTheory/group-basics/group.md)

## Proof depends on

None.

## Sources

- Mikhail Ershov, Gili Golan, and Mark Sapir, *The Tarski numbers of groups*, Adv. Math. 284 (2015), 21–53, [DOI 10.1016/j.aim.2015.07.010](https://doi.org/10.1016/j.aim.2015.07.010); [arXiv:1401.2202v4](https://arxiv.org/abs/1401.2202v4), Definition 1.1 and Definition 2.1.
- Tullio Ceccherini-Silberstein and Michel Coornaert, *Cellular Automata and Groups*, Springer Monographs in Mathematics, Springer (2010), [DOI 10.1007/978-3-642-14034-1](https://doi.org/10.1007/978-3-642-14034-1), Chapter 4, Section 4.8.
