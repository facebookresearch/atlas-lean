# A finite set of Wang tiles tiles the plane iff it tiles every octant

For a finite set of Wang tiles, tiling the whole plane, tiling the quarter plane, tiling every square $[0, k] \times [0, k]$ and tiling every isosceles right triangle $\{(m, n) : 0 \le m \le n \le k\}$ are equivalent.

Let $\mathcal W \subseteq \mathbb N^4$ be a finite set of [Wang tiles](wang-tilings-of-regions.md), and for $k \in \mathbb N$ let

$$
\mathbb Q(k) = \{(m, n) \in \mathbb Z^2 : 0 \le m, n \le k\}, \qquad \mathbb O(k) = \{(m, n) \in \mathbb Z^2 : 0 \le m \le n \le k\}
$$

be the $k$-quadrant and the $k$-octant. Then the following are equivalent, where "tiles" is meant in the sense of [tilings of regions](wang-tilings-of-regions.md):

1. $\mathcal W$ tiles $\mathbb Z^2$;
2. $\mathcal W$ tiles $\mathbb N^2 = \{(m, n) \in \mathbb Z^2 : m, n \ge 0\}$;
3. $\mathcal W$ tiles $\mathbb Q(k)$ for every $k \in \mathbb N$;
4. $\mathcal W$ tiles $\mathbb O(k)$ for every $k \in \mathbb N$.

## Remarks

The source states: "**Lemma 2.13.** *For any finite collection of tiles $\mathcal W$, the following are equivalent:* 1. *$\mathcal W$ tiles $\mathbb Z^2$.* 2. *$\mathcal W$ tiles $\mathbb N^2$.* 3. *For all $k \in \mathbb N$, $\mathcal W$ tiles $\mathbb Q(k)$.* 4. *For all $k \in \mathbb N$, $\mathcal W$ tiles $\mathbb O(k)$.*" (p. 8), where "for $k \in \mathbb N$ we denote the $k$-quadrant $\mathbb Q(k) := [0, k] \times [0, k] = \{(m, n) \mid 0 \le m, n \le k\}$ and the $k$-octant $\mathbb O(k) := \{(m, n) \mid 0 \le m \le n \le k\}$." (p. 8).

## Depends on

- [Tilings of a region of the plane by a finite set of Wang tiles](wang-tilings-of-regions.md)

## Proof depends on

- [Compactness criterion for Wang tilings](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/exists-valid-iff-squares.md)
- [Restriction of a plane tiling](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/restrict.md)

## Sources

- S. B. Knudstorp, "Undecidability in relevant logic", *The Journal of Symbolic Logic*, First View, pp. 1–27, published online 25 November 2026, [doi:10.1017/jsl.2026.10277](https://doi.org/10.1017/jsl.2026.10277); read in the published open-access version, whose page and theorem numbers are used here: Section 2.3, the definitions of $\mathbb Q(k)$ and $\mathbb O(k)$ and Lemma 2.13 with its proof, pp. 8–9. The latest preprint is [arXiv:2605.29880v2](https://arxiv.org/abs/2605.29880v2).
