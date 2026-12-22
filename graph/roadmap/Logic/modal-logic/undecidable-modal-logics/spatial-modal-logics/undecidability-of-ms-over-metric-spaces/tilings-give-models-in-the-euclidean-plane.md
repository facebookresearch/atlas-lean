# A tiling of ℕ × ℕ makes the tiling formula true in a model on the Euclidean plane

Let $T = \{T_1, \dots, T_l\}$ be a finite set of tile types, listed and colored as on the page on the [tiling formula](ms1-tiling-formula.md) $\varphi_T$. Suppose that $T$ tiles $\mathbb{N} \times \mathbb{N}$: there is a map $\tau : \mathbb{N} \times \mathbb{N} \to T$ such that

$$
\mathrm{right}(\tau(n, m)) = \mathrm{left}(\tau(n + 1, m)), \qquad \mathrm{up}(\tau(n, m)) = \mathrm{down}(\tau(n, m + 1))
$$

for all $n, m \in \mathbb{N}$, that is, a solution of the [quadrant tiling problem](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md) for $T$ with the matching relations $H = \{(s, t) \in T \times T : \mathrm{right}(s) = \mathrm{left}(t)\}$ and $V = \{(s, t) \in T \times T : \mathrm{up}(s) = \mathrm{down}(t)\}$. Then $\varphi_T$ is [true](../../holds-2-2.md) in some [model](../../model-2.md) on the Euclidean plane $(\mathbb{R}^2, d_2)$, the [distance space](../../distance-space.md) with $d_2(x, y) = \sqrt{(x_1 - y_1)^2 + (x_2 - y_2)^2}$.

## Remarks

The source states this result as Lemma 3.2 (p. 273), the first of the two steps by which it shows that the conjunction of $\neg(\chi_{0,0} \sqsubseteq \bot)$ with $\Gamma$ is satisfiable in $\mathcal{K}$ exactly when $T$ tiles $\mathbb{N} \times \mathbb{N}$ (p. 273). Its proof builds the model from closed discs. Given a tiling $\tau$, it lets $S(r)$ be the closed disc of radius $9$ about a point $r \in \mathbb{R}^2$ and defines a model $\mathfrak{B}$ on $\langle \mathbb{R}^2, d_2 \rangle$ in which, for $i, j \le 4$ and each $k \le l$, $X_i^{\mathfrak{B}}$ is the union of the discs $S(20(5n + i), 20m)$ over all $m, n \in \mathbb{N}$, $Y_j^{\mathfrak{B}}$ is the union of the discs $S(20n, 20(5m + j))$, and $Z_k^{\mathfrak{B}}$ is the union of the discs $S(20n, 20m)$ with $\tau(n, m) = T_k$; it leaves to the reader the check that this model satisfies the formulas, with a pointer to its Figure 1 (p. 273).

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
