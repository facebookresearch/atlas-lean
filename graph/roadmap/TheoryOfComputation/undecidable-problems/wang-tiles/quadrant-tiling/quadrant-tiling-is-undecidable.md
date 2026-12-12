# Quadrant tiling is undecidable

There is no algorithm deciding, given a finite tile set and horizontal and vertical matching relations, whether it has a tiling of $\mathbb N\times\mathbb N$. Greenfeld and Tao's Corollary 2.7 states this for a nonempty finite set of pips.

## Depends on

- [The quadrant tiling problem](quadrant-tiling-problem.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The tiling problem is undecidable](../the-tiling-problem-is-undecidable.md)
- [Compactness criterion for Wang tilings](../exists-valid-iff-squares.md)
- [Equivalent board domains for domino solvability](../translational-tiling-problems/equivalent-board-domains-for-domino-solvability.md)

## Expansion

The transfer starts from plane Wang tilability: the horizontal and vertical matching relations encode equality of the colors on shared edges, and the board equivalence above passes from the plane to the quadrant. This is the unseeded problem, not the origin-constrained or recurrent tiling problem.

## Sources

- R. Greenfeld and T. Tao, [*Undecidability of translational monotilings*](https://doi.org/10.4171/JEMS/1673), *Journal of the European Mathematical Society*, published online 2025. [arXiv:2309.09504v2](https://arxiv.org/abs/2309.09504v2), Definition 2.2, Lemma 2.5 and Corollary 2.7.

- P. A. Bonatti, C. Lutz and F. Wolter, [*The Complexity of Circumscription in Description Logic*](https://jair.org/index.php/jair/article/download/10620/25399), *Journal of Artificial Intelligence Research* 35 (2009), 717–773, doi:10.1613/jair.2763, §6.2, p. 750 (undecidability attributed to Berger immediately before Definition 26).
- A. Artale, R. Kontchakov, V. Ryzhikov and M. Zakharyaschev, [*Past and Future of DL-Lite*](https://ojs.aaai.org/index.php/AAAI/article/download/7580/7441), *AAAI 2010*, pp. 243–248, doi:10.1609/aaai.v24i1.7580, p. 247, proof of Theorem 5 (the same undecidable quadrant problem with Wang edge colours).
