# Global satisfiability for K × K is undecidable

There is no algorithm that, given a bimodal formula $\varphi$ with a horizontal and a vertical modality and no diagonal constant, decides whether $\varphi$ is true at every world of some model on the product of two arbitrary nonempty unimodal Kripke frames. There is no finiteness or functionality restriction on the factors.

## Proof

Marx reduces the $\mathbb N\times\mathbb N$ tiling problem (Theorem 2.1(iii)) using $T\mapsto\varphi_T$. The formula captures quadrant tiling over $\mathbf{Alt}^2$ products; for these particular formulas global satisfiability over $\mathbf{Alt}^2$ products is equivalent to global satisfiability over $\mathbf K^2$ products.

## Depends on

- [Products and commutators of modal logics](products-and-commutators-of-modal-logics.md)
- [Global satisfiability over bimodal product frames](global-satisfiability-over-product-frames.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Marx’s tiling formula characterizes quadrant tilings in Alt²](marx-quadrant-tiling-in-alt-squared.md)
- [Marx’s tiling formula is globally satisfiable in Alt² iff in K²](marx-tiling-in-alt-squared-iff-k-squared.md)
- [The plane tiling problem is undecidable](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md)
- [Compactness criterion for Wang tilings](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/exists-valid-iff-squares.md)
- [Quadrant tiling is undecidable](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-is-undecidable.md)
- [Marx’s quadrant-tiling formula](marx-quadrant-tiling-formula.md)

## Expansion

Record the exact quadrant undecidability premise and the effective construction of the formula code from the finite tile input as proof prerequisites. For the tiling premise, Proposition 3.1.3 of Börger, Grädel and Gurevich identifies existence of a plane tiling with existence of a quadrant tiling for the same domino system. Its proof takes valid tilings of squares of all radii from a quadrant tiling and uses König’s lemma to obtain a plane tiling; the compactness criterion above records the finite-square test for the plane.

- Prove that the map sending a finite set $T = \{T_1, \dots, T_k\}$ of Wang tiles to [Marx’s quadrant-tiling formula](marx-quadrant-tiling-formula.md) $\varphi_T$, the conjunction of the formulas AX 0 to AX 4 over the variables $t_1, \dots, t_k$, is computable (Marx, 1999, proof of Theorem 2.4).

## Sources

- M. Marx, "Complexity of products of modal logics", *Journal of Logic and Computation* 9(2):197–214, 1999, doi:10.1093/logcom/9.2.197; [author's copy](https://staff.fnwi.uva.nl/m.j.marx/pub/products.pdf), §1, pp. 2–4 (product frames and the decision problem), §2, p. 6 (Theorem 2.1(iii), quadrant tiling), and §2.1, pp. 9–10 (the $\mathbf K^2$ case of Theorem 2.4).
- E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Springer, 1997, [authors’ copy](https://web.eecs.umich.edu/~gurevich/Books/00.pdf), §3.1.1, p. 89, Definition 3.1.2 and Proposition 3.1.3 (domino systems and equivalence of the plane and quadrant problems).
