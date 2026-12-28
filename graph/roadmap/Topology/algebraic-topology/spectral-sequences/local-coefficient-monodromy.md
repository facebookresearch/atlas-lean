# Fibre monodromy and local coefficients

Let $p\colon E\to B$ be a Serre fibration, and write $F_b=p^{-1}(b)$. For a path $\gamma$ from $b_0$ to $b_1$, let $E_\gamma=I\times_B E$ be the pullback over the interval. The two endpoint inclusions $i_j\colon F_{b_j}\to E_\gamma$ are weak homotopy equivalences. Their maps on singular homology give the transport $(i_1)_*^{-1}\circ(i_0)_*\colon H_q(F_{b_0};R)\to H_q(F_{b_1};R)$.

Transport depends on the homotopy class of the path relative to its endpoints, and concatenation composes the transports. Hence $b\mapsto H_q(F_b;R)$ is a local system $\mathcal H_q(F;R)$ on the fundamental groupoid of $B$. At a basepoint, loops act on the fibre homology; this is the *monodromy action*. When $B$ is simply connected, this local system is isomorphic to the constant system with value the homology of a chosen fibre. A connected base alone does not make the action trivial.

Cohomology is contravariant. The covariant cohomology local system therefore assigns to $\gamma$ the isomorphism $i_1^*\circ(i_0^*)^{-1}$. This is the pullback convention for the reversed path, and transport preserves the fibre cup product.

## Depends on

- [Serre fibrations](../homotopy-theory/serre-fibration.md)
- [Local coefficients](../homology-cohomology/local-coefficients.md): a local system specifies how the group at one vertex is compared with the group at another.
- [Singular homology with coefficients](../homology-cohomology/singular-homology-functor.md): maps on ordinary fibre homology supply the covariant transports.
- [Singular cohomology with coefficients](../homology-cohomology/singular-cohomology-coefficients.md): pullbacks on fibre cohomology instead use the reversed path.
- [Paths](../homotopy-theory/paths-and-path-homotopies/path-topological-space.md)
- [Homotopies relative to a subset](../homotopy-theory/higher-homotopy-groups/homotopy-relative-subset.md): the fixed subset of $I$ is $\{0,1\}$.
- [Subspace topology](../../topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md): the pullback consists of the pairs $(t,e)\in I\times E$ with $\gamma(t)=p(e)$.
- [Product topology](../../topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md): the ambient topology on $I\times E$.
- [Reverse of a path](../homotopy-theory/paths-and-path-homotopies/inverse-path.md)
- [Weak homotopy equivalence](../homotopy-theory/higher-homotopy-groups/weak-homotopy-equivalence.md): the comparison includes path components, even for disconnected fibres.
- [The fundamental groupoid](../homotopy-theory/fundamental-groupoid.md): path classes, concatenation and reversal specify the arrows, composition and inverses.
- [The fundamental group](../fundamental-group/fundamental-group.md): the loops at a chosen object give the monodromy action.
- [Simply connected spaces](../simply-connected-spaces/simply-connected.md)
- [The cup product](../homology-cohomology/cup-product.md): the product on fibre cohomology uses a commutative coefficient ring $R$ with unit.

## Proof depends on

- [Weak homotopy equivalences induce singular homology isomorphisms](../homology-cohomology/singular-homology/weak-equivalence-homology-isomorphism.md): apply this to the two endpoint fibres of the fibration pulled back along a path.
- [The long exact homotopy sequence of a pair](../homotopy-theory/higher-homotopy-groups/homotopy-les-pair.md): disk lifting identifies the relative homotopy groups of the total space and fibre over an interval with the homotopy groups of the interval.
- [Path lifting](../homotopy-theory/serre-fibrations/exists-path-lift.md): access to a chosen fibre from each path component of the pullback.
- [Lifting disk homotopies with prescribed boundary values](relative-disk-lifting.md): the boundary data for a relative disk in the interval or square pullback.
- [The compression criterion](../homotopy-theory/higher-homotopy-groups/homotopy-compression-criterion.md): vanishing of a relative class, including in degree one.
- [The homotopy sequence of a Serre fibration](../stable-homotopy-theory/unstable-to-stable-and-serre-finiteness/fibration-homotopy-long-exact-sequence.md): the comparison of relative homotopy with homotopy of the base.
- [Homotopy invariance of homology with coefficients](../homology-cohomology/singular-homology/relative-homology-coefficients-homotopy-invariance.md): equality of the maps induced by the two corner inclusions on each constant side of the square.
- [Homotopy invariance of cohomology](cohomology-homotopy-invariance.md): equality of the corresponding restrictions.
- [Integral homology equivalences preserve cohomology](../../not-yet-classified/excision/is-iso-relative-cohomology-pullback-of-i.md): invertibility of the endpoint pullbacks, taking the relative subspaces to be empty.
- [Inversion identifies a groupoid with its opposite](../../../CategoryTheory/examples-of-categories/groupoids-and-connected-categories/inversion-equivalence.md): the change from contravariant to covariant transport.
- [Covering maps are Serre fibrations](../homotopy-theory/serre-fibrations/is-serre-fibration-of-is-covering-map.md): for testing whether connectedness forces trivial monodromy.
- [Degree-zero singular homology and path components](../../not-yet-classified/homology-zero/singular-homology-nat-iso.md): the induced maps for discrete fibres.

## Expansion

Compare the two path pullbacks inside the pullback over a homotopy square
relative to the endpoints. For concatenation, compare each half-interval
pullback with the whole one at their common fibre. Record these comparisons
for homology and for cohomology with the reversed path convention.

## Sources

- Haynes Miller, [*Lectures on Algebraic Topology*](https://math.mit.edu/~hrm/papers/lectures-905-906.pdf#page=213), MIT, August 27, 2021, Lecture 62, pp. 207–208, Theorem 62.1, and Lecture 67, pp. 230–231, Theorem 67.2, for the fibre coefficient systems and the contravariant graded algebra convention. Lecture 43, pp. 138–140, Proposition 43.4, describes transport by lifting the whole fibre for Hurewicz fibrations.
- Haynes Miller, [*Lectures on Algebraic Topology*](https://math.mit.edu/~hrm/papers/lectures-905-906.pdf#page=164), MIT, August 27, 2021, p. 158, discussion following Definition 48.4 and Proposition 48.6, for the homotopy sequence and relative lifting for Serre fibrations; Theorem 46.7, p. 150, and Lecture 27, p. 85, for the homology and cohomology comparisons.
- The mathlib Community, *mathlib4*, [`CategoryTheory.IsPullback.hasLiftingProperty`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/LiftingProperties/Limits.lean#L37-L44), for preservation of a right lifting property under pullback.
- Allen Hatcher, [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf), §1.1, “Local Coefficients,” for the fibre homology system.
- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/ATch4.pdf), Cambridge University Press, 2002, Theorem 4.41, whose proof only needs lifting for disks, and Proposition 4.21, for invariance of ordinary homology and cohomology under weak homotopy equivalences. Apply these to the pullback over the contractible interval to obtain the endpoint comparison.
- John McCleary, [*A User’s Guide to Spectral Sequences*](https://doi.org/10.1017/CBO9780511626289.007), second edition, “The Leray–Serre spectral sequence I.”
