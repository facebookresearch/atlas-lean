# Undecidability with an infinite chessboard frame

Let $L$ be a normal bimodal logic containing $[\mathbf{K4},\mathbf{K4}]$. If some frame in $\mathrm{Fr}\,L$ is an $\infty$-chessboard, then membership of bimodal formulas in $L$ is undecidable. This does not require $L$ to be Kripke complete.

Here $\mathrm{Fr}\,L$ is the class of bimodal frames on which every formula in $L$ is valid.

## Depends on

- [Normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md)
- [Kripke frames for normal polymodal logics](../kripke-completeness-undecidability/kripke-frames-for-polymodal-logics.md)
- [Products and commutators of modal logics](products-and-commutators-of-modal-logics.md)
- [Commutator](../commutator.md)
- [Extra axioms of K4](../../soundness-and-completeness-of-normal-modal-logic/k4.md)
- [Bimodal chessboards](bimodal-chessboards.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The quadrant tiling problem](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)
- [Quadrant tiling is undecidable](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-is-undecidable.md)
- [Wang tiles and valid tilings](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)
- [The tiling problem is undecidable](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md)
- [Restriction of a plane tiling](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/restrict.md)
- [Compactness criterion for Wang tilings](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/exists-valid-iff-squares.md)
- [Horizontal and vertical ranks in a bimodal model](bimodal-model-ranks.md)
- [Diagonal enumeration of the quadrant grid](diagonal-enumeration-of-the-quadrant-grid.md)
- [Point-generated subframes of an n-frame](logics-between-the-commutator-of-s5-and-s5n/point-generated-subframes.md)
- [Truth at a point depends only on the subframe the point generates](logics-between-the-commutator-of-s5-and-s5n/truth-in-point-generated-subframes.md)
- [Decidability by multi-stack machines is closed under complement](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

Write $C=[\mathbf{K4},\mathbf{K4}]$. A bimodal formula $\psi$ is *$L$-satisfiable* if $\neg\psi\notin L$. For a finite set $\Theta$ of oriented Wang tiles, tiling the quadrant means matching adjacent edges on $\mathbb N^2$, with no prescribed tile at the origin and no recurrence condition.

Prerequisites still to link for the second proof of Theorem 2(ii):

- Kripke completeness of $C$. Every $L$-satisfiable formula holds at the root of some model on a rooted frame for $C$. Every formula true somewhere in a model on a frame in $\mathrm{Fr}\,L$ is $L$-satisfiable.
- The effective equivalence of quadrant tiling with arbitrary horizontal and vertical matching relations and quadrant tiling with oriented Wang tiles.
- The equivalence of three conditions on $\Theta$: it tiles the plane, it tiles the quadrant, and it tiles every finite initial segment of the diagonal enumeration. Each segment requires matches only between neighbours in that segment.
- The effective assignment to $\Theta$ of a bimodal formula $\Phi_\Theta$, the conjunction of the rank, grid and tile formulas.
- The rank witnesses (Lemma 1) and perfect rectangles (Lemma 4) in a model satisfying $\Phi_\Theta$ at the root of a rooted frame for $C$.
- If $\Theta$ tiles the quadrant, some valuation on each $\infty$-chessboard satisfies $\Phi_\Theta$ at the root (Lemma 7).
- If $\Phi_\Theta$ holds at the root of a model on a rooted frame for $C$, then $\Theta$ tiles every finite initial segment of the diagonal enumeration (Lemma 8).

## Sources

- D. Gabelaia, A. Kurucz, F. Wolter and M. Zakharyaschev, “Products of ‘transitive’ modal logics”, *Journal of Symbolic Logic* 70(3):993–1021, 2005, doi:10.2178/jsl/1122038925. Read in the [authors' copy](https://kuag19.github.io/homepage/prod.pdf): §2, p. 4 (Kripke completeness of the commutator); Theorem 2(ii), p. 7; §4, pp. 8–12 (Lemma 1); §5.1, pp. 14–18 (Lemma 4); §5.3, pp. 21–22, equations (60)–(63) and Lemmas 7–8; and §5.4, pp. 22–23 (using commutator completeness and the second proof of Theorem 2(ii)).
- A. Kurucz, “Combining modal logics”, *Handbook of Modal Logic*, Elsevier, 2007, pp. 869–924. Read in the [author's copy](https://kuag19.github.io/homepage/combi.pdf): §3.4, pp. 37–40, especially Lemmas 36–37 and the tiling discussion on pp. 39–40. The handbook's example uses a product of rooted Noetherian linear orders each having an infinite descending chain; the article gives the proof for an arbitrary $\infty$-chessboard frame for $L$.
- E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Springer, 1997. Read in the [authors' copy](https://web.eecs.umich.edu/~gurevich/Books/00.pdf): §3.1.1, Definition 3.1.2 and Proposition 3.1.3, p. 89 (domino systems as edge-matching tiles, and a system tiles $\mathbb{Z}\times\mathbb{Z}$ iff it tiles $\mathbb{N}\times\mathbb{N}$).
