# Any two 3-cycles are conjugate in the alternating group of a set with at least five elements

Let $X$ be a finite set with at least $5$ elements, and let $\sigma$ and $\tau$ be elements of the [alternating group](alternating-group.md) $A_X$ of $X$ that are both [3-cycles](cycles-and-transpositions/three-cycle.md). Then $\sigma$ and $\tau$ are conjugate in $A_X$: there is $g \in A_X$ with $\tau = g \sigma g^{-1}$.

## Sources

- Keith Conrad, *Simplicity of $A_n$*, expository notes, <https://kconrad.math.uconn.edu/blurbs/grouptheory/Ansimple.pdf> (PDF dated 15 December 2025), Lemma 2.2 and its proof, p. 2, for $X = \{1, \dots, n\}$ with $n \ge 5$.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`alternatingGroup.isThreeCycle_isConj`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Alternating.lean#L190 "alternatingGroup.isThreeCycle_isConj"), in `Mathlib.GroupTheory.SpecificGroups.Alternating`.
