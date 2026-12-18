# Cup products on group cohomology are characterized by their axioms

Let $G$ be a group. For $G$-modules $M$ and $N$, let $M \otimes N = M \otimes_{\mathbb{Z}} N$ with $G$ acting by
$g(m \otimes n) = gm \otimes gn$. The [cup products](../../not-yet-classified/cup-product/cup.md)
$H^r(G, M) \times H^s(G, N) \to H^{r+s}(G, M \otimes N)$, for $r, s \ge 0$, given on inhomogeneous cochains by the
[cochain formula](../../not-yet-classified/cup-product/inhomogeneous-cup-pairing-apply.md), form the only family of
bi-additive pairings $(m, n) \mapsto m \cup n$, defined for all $G$-modules $M, N$ and all $r, s \ge 0$, such that:

1. they are natural, as morphisms of functors when both sides are regarded as covariant bifunctors of $(M, N)$;
2. for $r = s = 0$, the pairing is $M^G \otimes N^G \to (M \otimes N)^G$, $m \otimes n \mapsto m \otimes n$;
3. if $0 \to M' \to M \to M'' \to 0$ is an exact sequence of $G$-modules that stays exact after tensoring with $N$,
   then $(\delta m'') \cup n = \delta(m'' \cup n)$ for $m'' \in H^r(G, M'')$ and $n \in H^s(G, N)$;
4. if $0 \to N' \to N \to N'' \to 0$ is an exact sequence of $G$-modules that stays exact after tensoring with $M$,
   then $m \cup \delta n'' = (-1)^r \delta(m \cup n'')$ for $m \in H^r(G, M)$ and $n'' \in H^s(G, N'')$.

Here $\delta$ denotes the connecting homomorphisms of the cohomology sequences.

## Expansion

For the pairing given by the cochain formula, the existing proofs of conditions 1, 3, and 4 over a commutative ring apply at $k=\mathbb Z$. Condition 2 is the degree-zero cup formula under the identification of zeroth cohomology with invariants. The coinduced embedding stays exact after tensoring over $\mathbb Z$, and its connecting maps are surjective in all nonnegative source degrees, including degree zero. The remaining step is the uniqueness argument: reduce the first degree when it is positive using the left connecting identity, and when the first degree is zero and the second is positive, reduce the second degree using the signed right connecting identity. The induction must compare two families in every bidegree starting from their agreement in bidegree $(0,0)$. Milne’s Proposition 1.38 sketches this dimension shift without writing out that comparison.

## Depends on

- [Cup](../../not-yet-classified/cup-product/cup.md), for the cup product on group cohomology
- [Inhomogeneous Cup Pairing apply](../../not-yet-classified/cup-product/inhomogeneous-cup-pairing-apply.md), for the cochain formula

## Proof depends on


- [The coinduced embedding splits over the integers](coinduced-embedding-splits-over-the-integers.md), for the exactness after tensoring used in the dimension shifting
- [Dimension shifting for natural endomorphisms](../group-homology-and-cohomology/map-eq-map-of-naturality.md), for the dimension-shifting pattern
- [Cup naturality](../../not-yet-classified/cup-product-naturality/cup-naturality.md), for condition 1
- [Cup delta left](../../not-yet-classified/cup-product-connector/cup-delta-left.md), for condition 3
- [Cup delta right](../../not-yet-classified/cup-product-connector/cup-delta-right.md), for condition 4
- [The degree-zero cup product tensors invariant elements](cup-product-in-degree-zero.md)
- [Connecting maps for the coinduced embedding are surjective](coinduced-connecting-maps-surject.md)

## Sources

- J. S. Milne, *Class Field Theory*, version 4.03 (2020),
  <https://www.jmilne.org/math/CourseNotes/CFT.pdf>: Chapter II, §1, Proposition 1.38 with its sketch of proof
  (p. 73).
