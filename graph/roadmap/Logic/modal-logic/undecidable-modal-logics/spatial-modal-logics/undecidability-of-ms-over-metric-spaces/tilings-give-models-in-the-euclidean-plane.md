# A tiling of ℕ × ℕ makes the tiling formula true in a model on the Euclidean plane

Let $T = \{T_1, \dots, T_l\}$ be a finite set of tile types, listed and colored as on the page on the [tiling formula](ms1-tiling-formula.md) $\varphi_T$. Suppose that $T$ tiles $\mathbb{N} \times \mathbb{N}$: there is a map $\tau : \mathbb{N} \times \mathbb{N} \to T$ such that

$$
\mathrm{right}(\tau(n, m)) = \mathrm{left}(\tau(n + 1, m)), \qquad \mathrm{up}(\tau(n, m)) = \mathrm{down}(\tau(n, m + 1))
$$

for all $n, m \in \mathbb{N}$, that is, a solution of the [quadrant tiling problem](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md) for $T$ with the matching relations $H = \{(s, t) \in T \times T : \mathrm{right}(s) = \mathrm{left}(t)\}$ and $V = \{(s, t) \in T \times T : \mathrm{up}(s) = \mathrm{down}(t)\}$. Then $\varphi_T$ is [true](../../holds-2-2.md) in some [model](../../model-2.md) on the Euclidean plane $(\mathbb{R}^2, d_2)$, the [distance space](../../distance-space.md) with $d_2(x, y) = \sqrt{(x_1 - y_1)^2 + (x_2 - y_2)^2}$.

## Remarks

The source states: "LEMMA 3.2. If $T$ tiles $\mathbb{N} \times \mathbb{N}$, then $\{\neg(\chi_{0,0} \sqsubseteq \bot)\} \cup \Gamma$ is satisfiable in the 2-dimensional Euclidean space $\langle \mathbb{R}^2, d_2 \rangle$." (p. 273), as the first of two steps towards showing "that the conjunction of formulas in $\{\neg(\chi_{0,0} \sqsubseteq \bot)\} \cup \Gamma$ is satisfiable in $\mathcal{K}$ iff $T$ can tile $\mathbb{N} \times \mathbb{N}$." (p. 273). It defines tilings by asking "whether there exists a function $\tau : \mathbb{N} \times \mathbb{N} \to T$ such that, for all $n, m \in \mathbb{N}$, we have $\mathrm{right}(\tau(n, m)) = \mathrm{left}(\tau(n + 1, m))$, $\mathrm{up}(\tau(n, m)) = \mathrm{down}(\tau(n, m + 1))$." (p. 272), and the plane as one of "the $n$-dimensional Euclidean spaces $\langle \mathbb{R}^n, d_n \rangle$ with the metric $d_n(\vec{x}, \vec{y}) = \sqrt{\sum_{i=1}^n (x_i - y_i)^2}$." (p. 261). Its proof builds the model from closed discs: "Suppose $\tau : \mathbb{N} \times \mathbb{N} \to T$ is a tiling. For $r \in \mathbb{R}^2$, put $S(r) = \{y \in \mathbb{R}^2 : d_2(r, y) \le 9\}$." and "Define a model $\mathfrak{B}$ on $\langle \mathbb{R}^2, d_2 \rangle$ by taking, for $i, j \le 4$ and $k \le l$, $X_i^{\mathfrak{B}} = \bigcup_{m, n \in \mathbb{N}} S(20(5n + i), 20m)$, $Y_j^{\mathfrak{B}} = \bigcup_{m, n \in \mathbb{N}} S(20n, 20(5m + j))$, $Z_k^{\mathfrak{B}} = \bigcup_{\tau(n, m) = T_k} S(20n, 20m)$. It is not difficult to see that this model satisfies $\{\neg(\chi_{0,0} \sqsubseteq \bot)\} \cup \Gamma$; see Figure 1." (p. 273).

## Depends on

- [The MS₁ tiling formula of a set of tile types](ms1-tiling-formula.md)
- [The quadrant tiling problem](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)
- [Wang tiles and valid tilings](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)
- [Holds](../../holds-2-2.md)
- [Model](../../model-2.md)
- [Distance Space](../../distance-space.md)

## Proof depends on

None.

## Sources

- O. Kutz, F. Wolter, H. Sturm, N.-Y. Suzuki and M. Zakharyaschev, "Logics of Metric Spaces", *ACM Transactions on Computational Logic* 4(2):260–294, 2003, doi:10.1145/635499.635504; read in the publisher's PDF as archived by the Internet Archive on 2 June 2020, <https://web.archive.org/web/20200602002840/https://dl.acm.org/doi/pdf/10.1145/635499.635504?download=true>, whose page numbers are used: Section 1, p. 261 (the Euclidean spaces $\langle \mathbb{R}^n, d_n \rangle$), and Section 3, p. 272 (tilings of $\mathbb{N} \times \mathbb{N}$) and Lemma 3.2 with its proof, p. 273.
