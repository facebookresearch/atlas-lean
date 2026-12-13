# A model of the tiling formula on a space with the triangle inequality gives a tiling of ℕ × ℕ

Let $T = \{T_1, \dots, T_l\}$ be a finite set of tile types, listed and colored as on the page on the [tiling formula](ms1-tiling-formula.md) $\varphi_T$, with its variables $Z_1, \dots, Z_l$ and its terms $\chi_{i,j}$ for $i, j \in \{0, \dots, 4\}$. Let $\mathfrak{B}$ be a [model](../../model-2.md) on a [distance space](../../distance-space.md) $(W, d)$ that satisfies the triangle inequality $d(x, z) \leq d(x, y) + d(y, z)$ for all $x, y, z \in W$, and suppose that $\varphi_T$ is [true](../../holds-2-2.md) in $\mathfrak{B}$. Write $s^{\mathfrak{B}}$ for the [denotation](../../denote.md) of a term $s$ in $\mathfrak{B}$. Then there is a map $f : \mathbb{N} \times \mathbb{N} \to W$ such that, for all $i, j \in \{0, \dots, 4\}$ and $k_1, k_2 \in \mathbb{N}$,

- (a) $f(5k_1 + i, 5k_2 + j) \in \chi_{i,j}^{\mathfrak{B}}$;
- (b) $d(f(k_1, k_2), f(k_1 + 1, k_2)) \leq 20$ and $d(f(k_1 + 1, k_2), f(k_1, k_2)) \leq 20$;
- (c) $d(f(k_1, k_2), f(k_1, k_2 + 1)) \leq 20$ and $d(f(k_1, k_2 + 1), f(k_1, k_2)) \leq 20$;

and the rule $\tau(n, m) = T_k$ if and only if $f(n, m) \in Z_k^{\mathfrak{B}}$, for $n, m \in \mathbb{N}$ and $k \in \{1, \dots, l\}$, defines a map $\tau : \mathbb{N} \times \mathbb{N} \to T$ that tiles $\mathbb{N} \times \mathbb{N}$:

$$
\mathrm{right}(\tau(n, m)) = \mathrm{left}(\tau(n + 1, m)), \qquad \mathrm{up}(\tau(n, m)) = \mathrm{down}(\tau(n, m + 1))
$$

for all $n, m \in \mathbb{N}$. In particular $\tau$ is a solution of the [quadrant tiling problem](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md) for $T$ with the matching relations $H = \{(s, t) \in T \times T : \mathrm{right}(s) = \mathrm{left}(t)\}$ and $V = \{(s, t) \in T \times T : \mathrm{up}(s) = \mathrm{down}(t)\}$.

## Remarks

The source states: "LEMMA 3.3. Suppose that a model $\mathfrak{B}$ based on a space $\langle W, d \rangle \in \mathcal{D}_{tr}$ satisfies the conjunction of $\{\neg(\chi_{0,0} \sqsubseteq \bot)\} \cup \Gamma$. Then there exists a function $f : \mathbb{N} \times \mathbb{N} \to W$ such that, for all $i, j \le 4$ and $k_1, k_2 \in \mathbb{N}$, (a) $f(5k_1 + i, 5k_2 + j) \in \chi_{i,j}^{\mathfrak{B}}$; (b) $d(f(k_1, k_2), f(k_1 + 1, k_2)) \le 20$ and $d(f(k_1 + 1, k_2), f(k_1, k_2)) \le 20$; (c) $d(f(k_1, k_2), f(k_1, k_2 + 1)) \le 20$ and $d(f(k_1, k_2 + 1), f(k_1, k_2)) \le 20$. The map $\tau : \mathbb{N} \times \mathbb{N} \to T$ defined by taking $\tau(n, m) = T_k$ iff $f(n, m) \in Z_k^{\mathfrak{B}}$, for all $k \le l$ and all $n, m \in \mathbb{N}$, is a tiling." (p. 274), where $\mathcal{D}_{tr}$ is "the class of all distance spaces satisfying the triangular inequality, (2)" (p. 266), that is, "$d(x, z) \le d(x, y) + d(y, z)$" (p. 261). The page adds that the rule defines a map, which the source's "defined by taking" presupposes.

## Depends on

- [The MS₁ tiling formula of a set of tile types](ms1-tiling-formula.md)
- [The quadrant tiling problem](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)
- [Wang tiles and valid tilings](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)
- [Model](../../model-2.md)
- [Distance Space](../../distance-space.md)
- [Holds](../../holds-2-2.md)
- [Denote](../../denote.md)

## Proof depends on

None.

## Sources

- O. Kutz, F. Wolter, H. Sturm, N.-Y. Suzuki and M. Zakharyaschev, "Logics of Metric Spaces", *ACM Transactions on Computational Logic* 4(2):260–294, 2003, doi:10.1145/635499.635504; read in the publisher's PDF as archived by the Internet Archive on 2 June 2020, <https://web.archive.org/web/20200602002840/https://dl.acm.org/doi/pdf/10.1145/635499.635504?download=true>, whose page numbers are used: Section 1, p. 261 (the triangular inequality), Section 2.1, p. 266 (the class $\mathcal{D}_{tr}$), and Section 3, Lemma 3.3 with its proof, p. 274.
