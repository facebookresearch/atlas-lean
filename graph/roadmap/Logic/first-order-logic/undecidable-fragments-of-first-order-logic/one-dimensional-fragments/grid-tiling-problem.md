# The ℕ × ℕ tiling problem

Let $C$ be a countably infinite set of colours. A *tile* is a map $t : \{R, L, T, B\} \to C$, written $t_X := t(X)$: a [Wang tile](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md) whose right (east), left (west), top (north) and bottom (south) edges carry the colours $t_R$, $t_L$, $t_T$ and $t_B$. For a finite set $\mathbb T$ of tiles, a *$\mathbb T$-tiling of $\mathbb N \times \mathbb N$* is a map $f : \mathbb N \times \mathbb N \to \mathbb T$ such that, for all $i, j \in \mathbb N$,

$$
f(i, j)_R = f(i + 1, j)_L \qquad \text{and} \qquad f(i, j)_T = f(i, j + 1)_B;
$$

these are the solutions of the instance $(\mathbb T, H_{\mathbb T}, V_{\mathbb T})$ of [the quadrant tiling problem](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md) with $H_{\mathbb T} := \{(t, t') \in \mathbb T \times \mathbb T : t_R = t'_L\}$ and $V_{\mathbb T} := \{(t, t') \in \mathbb T \times \mathbb T : t_T = t'_B\}$. The *$\mathbb N \times \mathbb N$ tiling problem* is the set of codes of the finite sets $\mathbb T$ of tiles for which a $\mathbb T$-tiling of $\mathbb N \times \mathbb N$ exists. No tile is prescribed at any position.

The page assumes that the colours are the natural numbers, $C = \mathbb N$, and that finite sets of tiles are coded by natural numbers through a coding computable in both directions: the code of a finite set of tiles is computable from the set, and from a number one can compute whether it codes a finite set of tiles and, if it does, the set.

## Remarks

The source states: "We recall the tiling problem of the infinite grid $\mathbb N \times \mathbb N$. A tile is a map $t : \{R, L, T, B\} \to C$, where $C$ is a countably infinite set of colours. We use the notation $t_X := t(X)$ for $X \in \{R, L, T, B\}$. Intuitively, $t_R$, $t_L$, $t_T$ and $t_B$ are the colours of the right edge, left edge, top edge and bottom edge of the tile $t$. Let $\mathbb T$ be a finite set of tiles. A $\mathbb T$-tiling of $\mathbb N \times \mathbb N$ is a function $f : \mathbb N \times \mathbb N \to \mathbb T$ that satisfies the following horizontal and vertical tiling conditions: $(T_H)$ For all $i, j \in \mathbb N$, if $f(i, j) = t$ and $f(i + 1, j) = t'$, then $t_R = t'_L$. $(T_V)$ For all $i, j \in \mathbb N$, if $f(i, j) = t$ and $f(i, j + 1) = t'$, then $t_T = t'_B$. Thus, $f$ is a proper tiling iff the colors on the matching edges of any two adjacent tiles coincide. The tiling problem for $\mathbb N \times \mathbb N$ asks whether for a finite set $\mathbb T$ of tiles, there is a $\mathbb T$-tiling of $\mathbb N \times \mathbb N$." (Appendix C, p. 290). It fixes no set of colours and no coding of sets of tiles; the page adds the colours as natural numbers and the coding.

## Depends on

- [Wang tiles and valid tilings](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)
- [The quadrant tiling problem](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)

## Sources

- L. Hella and A. Kuusisto, "One-dimensional Fragment of First-order Logic", in R. Goré, B. Kooi and A. Kurucz (eds.), *Advances in Modal Logic 10 (AiML 2014)*, College Publications, 2014, pp. 274–293; read in the [copy on the conference's website](http://www.aiml.net/volumes/volume10/Hella-Kuusisto.pdf), whose page numbers are given, and checked against arXiv:1404.4004v1 (<https://arxiv.org/abs/1404.4004v1>), its only version, which numbers the sections and results alike: Appendix C, p. 290 (tiles, $\mathbb T$-tilings and the tiling problem for $\mathbb N \times \mathbb N$).
