# Equivalent board domains for domino solvability

Let $W$ be a nonempty finite set and let $R_1,R_2\subseteq W^2$. A domino function on $\Omega\subseteq\mathbb Z^2$ assigns a pip in $W$ to each point, with each ordered adjacent pair in $R_1$ from left to right and in $R_2$ from bottom to top whenever both points belong to $\Omega$. The following are equivalent:

1. There is a domino function on $\mathbb Z^2$.
2. There is a domino function on $\mathbb N^2$, with $0\in\mathbb N$.
3. For every $r=(r_1,r_2)\in\mathbb N^2$ there is a domino function on the rectangle $[(0,0),r]$.
4. For every $r\in\mathbb N^2$ there is a domino function on the rectangle $[-r,r]$.

The rectangles contain all lattice points between their endpoints in coordinatewise order. In the last two conditions, the function may depend on the rectangle.

## Depends on

- [The quadrant tiling problem](../quadrant-tiling/quadrant-tiling-problem.md)

## Proof depends on

- [Tychonoff's theorem](../../../../Topology/compactness/tychonoff-theorem.md)

## Sources

- Rachel Greenfeld and Terence Tao, [*Undecidability of translational monotilings*](https://doi.org/10.4171/JEMS/1673), *Journal of the European Mathematical Society*, published online 2025. [arXiv:2309.09504v2](https://arxiv.org/abs/2309.09504v2), Definitions 2.1–2.2 and Lemma 2.5 and its proof.
