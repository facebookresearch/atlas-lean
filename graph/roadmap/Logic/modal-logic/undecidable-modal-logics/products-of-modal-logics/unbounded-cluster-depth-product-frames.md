# Undecidability with unbounded cluster-depth in product frames

Let $L$ be a normal bimodal logic determined by a class of Kripke frames, and suppose $\mathbf{K4} \times \mathbf{K4} \subseteq L$. Write $\mathrm{Fr}\,L$ for the class of all frames validating every formula of $L$.

Suppose that for every $k\in\mathbb N$ there is a product frame in $\mathrm{Fr}\,L$ whose cluster-depth is at least $k$. Then membership of bimodal formulas in $L$ is undecidable.

Cluster-depth here is the smaller of the two depths computed separately for the two accessibility relations. The product frame may depend on $k$, and infinite depth is allowed.

## Depends on

- [Normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md)
- [Kripke frames and validity for polymodal logic](../kripke-completeness-undecidability/kripke-frames-for-polymodal-logics.md)
- [Product frames](../frame-2.md)
- [Product logic](../product-logic.md)
- [Products, commutators and cluster-depth](products-and-commutators-of-modal-logics.md)
- [Extra axioms of K4](../../soundness-and-completeness-of-normal-modal-logic/k4.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Inclusion of the commutator in the product](products-and-commutators-of-modal-logics.md)
- [Validity of axiom 4 on a variable characterizes transitivity](../../unification-and-admissibility/frame-valid-box-four-atom-iff.md)
- [Bimodal validity passes to point-generated subframes](point-generated-bimodal-validity.md)
- [Validity on the rooted frames for a bimodal logic](validity-on-rooted-frames.md)
- [Point generation in a product acts coordinate by coordinate](logics-between-the-commutator-of-s5-and-s5n/generated-subframes-of-product-frames.md)
- [Bimodal chessboards](bimodal-chessboards.md)
- [Rooted transitive factors of depth at least k give a k-chessboard](rooted-products-are-chessboards.md)
- [Undecidability with an infinite chessboard frame](infinite-chessboard-modal-undecidability.md)
- [Non-enumerability with every finite chessboard rank but no infinite chessboard](no-infinite-chessboard-non-enumerability.md)
- [Recognizability and recursive enumerability](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable-iff-re-pred.md)
- [Post's theorem for multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable-iff-tm2-recognizable-and-t.md)

## Remarks

The source's claims beyond the statement above. Gabelaia et al. distinguish products of infinite depth from $\infty$-chessboards (§3, pp. 6–7). They obtain Theorem 1 from Theorem 2(ii) and Theorem 3 (§3, p. 7; §5.4, p. 22).

The identity with the commutator makes $\mathbf{K4} \times \mathbf{K4}$ a finitely axiomatizable example of an undecidable logic (Kurucz, remark after Theorem 34). Other standard examples are $\mathbf{S4} \times \mathbf{S4}$, $\mathbf{GL} \times \mathbf{GL}$ and $\mathbf{Grz} \times \mathbf{Grz}$ (Gabelaia et al., Corollary 3.1). By contrast, products with $\mathbf{S5}$-like or $\mathbf{K}$-like components are often decidable (Kurucz, §3.4, pp. 22–24). The expanding product of $\mathbf{GL.3}$ and $\mathbf{GL}$ is decidable, although their ordinary product is not (Gabelaia et al., 2006, §1, p. 3).

## Sources

- D. Gabelaia, A. Kurucz, F. Wolter and M. Zakharyaschev, “Products of ‘transitive’ modal logics”, *Journal of Symbolic Logic* 70(3):993–1021, 2005, doi:10.2178/jsl/1122038925. Read in the [authors' copy](https://kuag19.github.io/homepage/prod.pdf); locators in that copy: §2, p. 4 (product–commutator identity), §3, pp. 5–7 (depth and chessboards; Theorems 1–3 and Corollary 3.1), and §5.4, p. 22 (the use of Theorems 2 and 3).
- A. Kurucz, “Combining modal logics”, in P. Blackburn, J. van Benthem and F. Wolter (eds.), *Handbook of Modal Logic*, Studies in Logic and Practical Reasoning 3, Elsevier, 2007, pp. 869–924, doi:10.1016/S1570-2464(07)80018-8. Read in the [author's copy](https://kuag19.github.io/homepage/combi.pdf); locators in that copy: p. 3 (validity problem and Kripke completeness), Theorem 21, p. 18, and §3.4, pp. 22–24, 33 (Theorem 34(ii) and the remark that follows it).
- D. Gabelaia, A. Kurucz, F. Wolter and M. Zakharyaschev, “Non-primitive recursive decidability of products of modal logics with expanding domains”, *Annals of Pure and Applied Logic* 142(1–3):245–268, 2006, doi:10.1016/j.apal.2006.01.001. Read in the [authors' copy](https://kuag19.github.io/homepage/expand.pdf), §1, p. 3 in that copy.
