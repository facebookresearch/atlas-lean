# Invariant means and their permanence

These articles relate invariant means to the Følner condition and compare examples from finite, abelian and free groups. They also examine invariant means on subgroups, quotients and extensions.

- [Invariant set functions from Følner filters](invariant-set-functions-from-folner-filters.md)
- [A finitely generated group admits a left-invariant mean if and only if it satisfies the Følner condition](invariant-means-and-the-folner-condition.md)
- [Finite groups admit left-invariant means](finite-groups-admit-invariant-means.md)
- [Extending a proper filter to an ultrafilter](extending-a-filter-to-an-ultrafilter.md)
- [Ultrafilter convergence in a compact set](ultrafilter-convergence-in-a-compact-set.md)
- [Translation boundary of a symmetric integer interval](integer-interval-translation-boundary.md)
- [Symmetric integer intervals form a Følner sequence](folner-sequence-of-symmetric-integer-intervals.md)
- [Finitely generated abelian groups admit left-invariant means](finitely-generated-abelian-invariant-means.md)
- [Abelian groups admit left-invariant means](abelian-groups-admit-invariant-means.md)
- [A left-invariant mean on a locally compact group averages to a topologically invariant one](averaged-invariant-mean-on-a-locally-compact-group.md)
- [The free group of rank two admits no left-invariant mean](free-group-of-rank-two-admits-no-invariant-mean.md)
- [Subgroups of groups with a left-invariant mean admit one](invariant-means-pass-to-subgroups.md)
- [Homomorphic images of groups with a left-invariant mean admit one](invariant-means-pass-to-quotients.md)
- [A group admits a left-invariant mean exactly when a normal subgroup and its quotient do](invariant-means-and-extensions.md)
- [A group containing a free subgroup of rank two admits no left-invariant mean](groups-containing-free-subgroups-admit-no-invariant-mean.md)
- [Virtually solvable groups admit left-invariant means](virtually-solvable-groups-admit-invariant-means.md)
- [Coinvariants of bounded real functions on a group](coinvariants-of-bounded-real-functions.md)
- [Distance from the constant one to the span of translation differences](distance-from-one-to-translation-differences.md)
- [An invariant mean exists exactly when the bounded-function coinvariants are nonzero](invariant-means-and-nonzero-coinvariants.md)
- [Quasi-isometries induce isomorphisms of bounded-function coinvariants](quasi-isometries-and-bounded-function-coinvariants.md)
- [Admitting a left-invariant mean is a quasi-isometry invariant](transport-of-amenability-by-quasi-isometry.md)
- [Pushing an invariant mean through a surjective homomorphism](map-of-surjective.md)
- [Averaging over a finite group](of-fintype.md)
- [The mean induced on a subgroup by right-coset representatives](of-subgroup.md)

## Invariant means on abelian groups

The integer example concerns averages of bounded functions over symmetric intervals. The general abelian case uses limits over finitely generated subgroups. For a related fixed-point result, see the [Markov–Kakutani theorem for norm-compact convex sets](../../../../Analysis/fixed-point-theory/markov-kakutani-common-fixed-point.md).

A finitely additive probability on subsets and a mean on bounded functions are different objects. Mathlib's [`IsFoelner.amenable`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Group/FoelnerFilter.lean#L196-L203) gives an invariant finitely additive probability on measurable sets for a group action with an invariant measure and a Følner family along a proper filter. One application is the translation action of a group on itself with counting measure on all subsets. The [comparison with the Følner condition](invariant-means-and-the-folner-condition.md) discusses the passage to a mean.
