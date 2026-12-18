# Undecidability with unbounded cluster-depth in product frames

Let $L$ be a normal bimodal logic determined by a class of Kripke frames, and suppose $\mathbf{K4} \times \mathbf{K4} \subseteq L$. If for every $k \in \mathbb{N}$ there is a product frame in $\mathrm{Fr}\,L$ whose cluster-depth is at least $k$, then membership of bimodal formulas in $L$ is undecidable. Here cluster-depth is the minimum of the depths of the two accessibility relations on the product frame.

## Depends on

- [Products, commutators and cluster-depth](products-and-commutators-of-modal-logics.md)
- [Extra axioms of K4](../../soundness-and-completeness-of-normal-modal-logic/k4.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Products and commutators of modal logics](products-and-commutators-of-modal-logics.md): product frames, the commutator and the inclusion $[\mathbf{K4},\mathbf{K4}] \subseteq \mathbf{K4} \times \mathbf{K4}$, so every frame for $L$ is a frame for $[\mathbf{K4},\mathbf{K4}]$.
- [Bimodal chessboards](bimodal-chessboards.md).
- [Undecidability with an infinite chessboard frame](infinite-chessboard-modal-undecidability.md).
- [Diagonal enumeration of the quadrant grid](diagonal-enumeration-of-the-quadrant-grid.md).
- [Recognizability and recursive enumerability](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-recognizable-iff-re-pred.md).
- [Post's theorem for multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable-iff-tm2-recognizable-and-t.md).

## Expansion

Gabelaia et al. derive Theorem 1 from two cases. When there is an $\infty$-chessboard, Theorem 2(ii) applies. The other case uses the blank-tape halting reduction in the proof of Theorem 3: in the absence of an $\infty$-chessboard, the construction cannot continue through all ranks, while a sufficiently large $k$-chessboard supplies ranks for a halting run. The reduction uses the [diagonal grid enumeration](diagonal-enumeration-of-the-quadrant-grid.md) to index tape cells at successive times (§§5.2 and 5.4, pp. 18–21 and 23–24). It is not the tiling reduction from Theorem 2(ii).

The proof still needs the passage from the depth hypothesis to rooted $k$-chessboard witnesses for every $k$, using the product observation in §3, p. 6, and restriction to rooted generated subframes. It also needs the logic of the rooted witness class to be $L$ and the exact blank-tape halting reduction for the case with no $\infty$-chessboard, including the passage from satisfiability to non-enumerability. Arbitrarily large cluster-depth alone is not the same as the $\infty$-chessboard condition (§3, pp. 6–7).

## Remarks

The identity with the commutator makes $\mathbf{K4} \times \mathbf{K4}$ a finitely axiomatizable example of an undecidable logic (Kurucz, remark after Theorem 34). Other standard examples are $\mathbf{S4} \times \mathbf{S4}$, $\mathbf{GL} \times \mathbf{GL}$ and $\mathbf{Grz} \times \mathbf{Grz}$ (Gabelaia et al., Corollary 3.1). By contrast, products with $\mathbf{S5}$-like or $\mathbf{K}$-like components are often decidable (Kurucz, §3.4, pp. 22–24). The expanding product of $\mathbf{GL.3}$ and $\mathbf{GL}$ is decidable, although their ordinary product is not (Gabelaia et al., 2006, §1, p. 3).

## Sources

- D. Gabelaia, A. Kurucz, F. Wolter and M. Zakharyaschev, “Products of ‘transitive’ modal logics”, *Journal of Symbolic Logic* 70(3):993–1021, 2005, doi:10.2178/jsl/1122038925. Read in the [authors' copy](https://kuag19.github.io/homepage/prod.pdf); locators in that copy: §2, p. 4 (product–commutator identity), §3, pp. 5–7 (depth and chessboards; Theorems 1–3 and Corollary 3.1).
- A. Kurucz, “Combining modal logics”, in P. Blackburn, J. van Benthem and F. Wolter (eds.), *Handbook of Modal Logic*, Studies in Logic and Practical Reasoning 3, Elsevier, 2007, pp. 869–924, doi:10.1016/S1570-2464(07)80018-8. Read in the [author's copy](https://kuag19.github.io/homepage/combi.pdf); locators in that copy: p. 3 (validity problem and Kripke completeness), Theorem 21, p. 18, and §3.4, pp. 22–24, 33 (Theorem 34(ii) and the remark that follows it).
- D. Gabelaia, A. Kurucz, F. Wolter and M. Zakharyaschev, “Non-primitive recursive decidability of products of modal logics with expanding domains”, *Annals of Pure and Applied Logic* 142(1–3):245–268, 2006, doi:10.1016/j.apal.2006.01.001. Read in the [authors' copy](https://kuag19.github.io/homepage/expand.pdf), §1, p. 3 in that copy.
