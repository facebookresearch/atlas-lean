# A nontrivial normal subgroup of the alternating group of degree at least five contains a 3-cycle

Let $n \ge 5$ and let $N$ be a [normal subgroup](../../../group-basics/normal-subgroup.md) of the [alternating group](../alternating-group.md) $A_n$ of $\{1, \dots, n\}$ with $N \ne \{1\}$. Then $N$ contains a [3-cycle](../cycles-and-transpositions/three-cycle.md).

## Depends on

- [Alternating group on a finite set](../alternating-group.md)
- [Normal subgroup](../../../group-basics/normal-subgroup.md)
- [3-cycle](../cycles-and-transpositions/three-cycle.md)

## Proof depends on

- [Every permutation of a finite set is a product of disjoint cycles in exactly one way](../cycles-and-transpositions/disjoint-cycle-decomposition.md)

## Remarks

Mathlib's [`alternatingGroup.normal_subgroup_eq_bot_or_eq_top`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Alternating/Simple.lean#L191 "alternatingGroup.normal_subgroup_eq_bot_or_eq_top") states that for a finite set $X$ with at least $5$ elements every normal subgroup of the alternating group of $X$ is trivial or the whole group. The declaration does not mention 3-cycles. For the dichotomy together with nontriviality, see [The alternating group on a finite set with at least five elements is simple](alternating-group-simple.md).

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), https://www.jmilne.org/math/CourseNotes/GT.pdf, Chapter 4, Lemma 4.36 and its proof, pp. 69–70.
