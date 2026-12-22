# Snake structures

For each $N \in \mathbb N \cup \{\infty\}$, the $N$-snake $\mathfrak S_N$ is a triangular grid-like relational structure over $\sigma = \{B, T_0, T_1, T_2, E, H, V, P\}$ whose column $n$ has $n + 1$ elements when $n$ is even and $n + 2$ elements when $n$ is odd, with vertical edges $V$ alternating direction between columns and transitive path relation $P$ given by the boustrophedon ordering $<_{\mathbb S}$.

Let $\sigma := \{B, T_0, T_1, T_2, E, H, V, P\}$ be the relational signature with unary predicates $B, T_0, T_1, T_2, E$ and binary predicates $H, V, P$ (with $P$ the distinguished regular predicate and all others ordinary first-order predicates).

Fix $N \in \mathbb N \cup \{\infty\}$. The domain $\mathbb S_N \subseteq \mathbb N^2$ consists of all pairs $(n, m) \in \mathbb N^2$ such that:

- $m \le n \le N$, when $n$ is even;
- $m \le n + 1$ and $n \le N$ (equivalently $m - 1 \le n \le N$ in $\mathbb Z$), when $n$ is odd,

where $n \le \infty$ holds for all $n \in \mathbb N$. In particular, $\mathbb S_0 = \{(0, 0)\}$.

The *snake ordering* (or *boustrophedon ordering*) $<_{\mathbb S}$ on $\mathbb S_N$ is defined by $(n, m) <_{\mathbb S} (n', m')$ if and only if:

- $n < n'$, or
- $n = n'$ and either ($n$ is odd and $m < m'$) or ($n$ is even and $m' < m$).

The *$N$-snake* $\mathfrak S_N := (\mathbb S_N, \cdot^{\mathfrak S_N})$ is the $\sigma$-structure given by:

- $E^{\mathfrak S_N} := \{(n, m) \in \mathbb S_N : n \text{ is even}\}$;
- $B^{\mathfrak S_N} := \{(n, 0) \in \mathbb S_N\}$;
- $T_i^{\mathfrak S_N} := \{(n, m) \in \mathbb S_N : (n, m + i + 1) \notin \mathbb S_N \text{ and } (n, m + i) \in \mathbb S_N\}$ for $i \in \{0, 1, 2\}$;
- $V^{\mathfrak S_N} := V^{\mathfrak S_N}_{\mathrm{even}} \cup V^{\mathfrak S_N}_{\mathrm{odd}}$, where

    $$
    V^{\mathfrak S_N}_{\mathrm{even}} := \{((n, m), (n, m - 1)) \in \mathbb S_N^2 : n \text{ is even}\}, \qquad V^{\mathfrak S_N}_{\mathrm{odd}} := \{((n, m), (n, m + 1)) \in \mathbb S_N^2 : n \text{ is odd}\};
    $$

- $H^{\mathfrak S_N} := \{((n, m), (n + 1, m)) \in \mathbb S_N^2\}$;
- $P^{\mathfrak S_N} := \{((n, m), (n', m')) \in \mathbb S_N^2 : (n, m) <_{\mathbb S} (n', m')\}$.

For $(a, b) \in \mathbb S_\infty$, the *initial segment* $\mathfrak S_{(a, b)}$ is the induced substructure of $\mathfrak S_\infty$ on the domain $\{(n, m) \in \mathbb S_\infty : (n, m) \le_{\mathbb S} (a, b)\}$. For each $N \in \mathbb N$, the *final pair* of column $N$ is $(N, 0)$ when $N$ is even and $(N, N + 1)$ when $N$ is odd; for the final pair $(N, M)$ of column $N$, $\mathfrak S_{(N, M)} = \mathfrak S_N$.

For any $(n, m) \in \mathbb S_\infty$, its immediate successor $(n', m')$ under $<_{\mathbb S}$ is:

- $(n + 1, 0)$ if $n$ is even and $m = 0$, and $(n, m - 1)$ if $n$ is even and $m > 0$;
- $(n + 1, n + 1)$ if $n$ is odd and $m = n + 1$, and $(n, m + 1)$ if $n$ is odd and $m \le n$.

## Remarks

This is Definition 5.1 of Bednarczyk and Kieroński, KR 2025 (Section 5, p. 96; also arXiv:2509.09218v1, p. 8). Both copies print $B^{\mathfrak S} := \{(0, m) \in \mathbb S_N\}$; Figure 3 (KR 2025, p. 96), the accompanying description that $B$ labels the bottom of the grid (p. 96), and property $(\clubsuit)$ in Appendix C.2 of arXiv:2509.09218v1 (p. 16) all interpret $B$ as the bottom row $m = 0$, so the page writes $B^{\mathfrak S_N} := \{(n, 0) \in \mathbb S_N\}$. For $\mathfrak S_{(a, b)}$, Definition 5.1 writes $(a, b) \in \mathbb N^2$; the page restricts to $(a, b) \in \mathbb S_\infty$ so that $(a, b)$ lies in $\mathfrak S_{(a, b)}$ and the immediate-successor formula applies to every $(n, m) \in \mathbb S_\infty$.

## Depends on

None.

## Proof depends on

None.

## Sources

- B. Bednarczyk and E. Kieroński, "Guarded Fragments Meet Dynamic Logic: The Story of Regular Guards", in *Proceedings of the 22nd International Conference on Principles of Knowledge Representation and Reasoning (KR 2025)*, 2025, pp. 89–99, [doi:10.24963/kr.2025/9](https://doi.org/10.24963/kr.2025/9); open-access proceedings PDF at <https://proceedings.kr.org/2025/9/kr2025-0009-bednarczyk-et-al.pdf>: Section 5, Definition 5.1 and Figure 3, p. 96.
- B. Bednarczyk and E. Kieroński, "Guarded Fragments Meet Dynamic Logic: The Story of Regular Guards (Extended Version)", arXiv:2509.09218v1 (11 September 2025), <https://arxiv.org/abs/2509.09218v1>, an unrefereed preprint: Section 5, Definition 5.1, p. 8; Appendix C.2, p. 16.
