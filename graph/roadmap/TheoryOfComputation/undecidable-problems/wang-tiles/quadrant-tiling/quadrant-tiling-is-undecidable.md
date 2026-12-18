# Quadrant tiling is undecidable

There is no algorithm deciding, given a finite tile set and horizontal and vertical matching relations, whether it has a tiling of $\mathbb N\times\mathbb N$.

## Depends on

- [The quadrant tiling problem](quadrant-tiling-problem.md)
- [Decidability by multi-stack machines](../../../models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The tiling problem is undecidable](../the-tiling-problem-is-undecidable.md)
- [Compactness criterion for Wang tilings](../exists-valid-iff-squares.md)

## Expansion

Link the transfer from plane Wang tilability to quadrant tilability: the matching relations encode the horizontal and vertical colour equalities, and compactness is used to pass from arbitrarily large finite squares to the plane. This is the unseeded problem, not the origin-constrained or recurrent tiling problem.

## Sources

- P. A. Bonatti, C. Lutz and F. Wolter, [*The Complexity of Circumscription in Description Logic*](https://jair.org/index.php/jair/article/download/10620/25399), *Journal of Artificial Intelligence Research* 35 (2009), 717–773, doi:10.1613/jair.2763, §6.2, p. 750 (undecidability attributed to Berger immediately before Definition 26).
- A. Artale, R. Kontchakov, V. Ryzhikov and M. Zakharyaschev, [*Past and Future of DL-Lite*](https://ojs.aaai.org/index.php/AAAI/article/download/7580/7441), *AAAI 2010*, pp. 243–248, doi:10.1609/aaai.v24i1.7580, p. 247, proof of Theorem 5 (the same undecidable quadrant problem with Wang edge colours).
