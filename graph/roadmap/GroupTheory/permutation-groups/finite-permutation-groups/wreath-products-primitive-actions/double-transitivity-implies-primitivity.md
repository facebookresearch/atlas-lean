# Double pretransitivity implies preprimitivity

Let a group $G$ act on a set $X$. Suppose that for any two ordered pairs of distinct points of $X$, some $g\in G$ carries the first pair to the second, in order. Then any point of $X$ can be sent to any other, and every [nonempty block](block-translate-criterion.md) is either all of $X$ or is a singleton. Here these conditions do not exclude an empty or one-point set.

## Sources

- J. S. Milne, [*Group Theory*](https://www.jmilne.org/math/CourseNotes/GT.pdf), v4.01 (2025), Chapter 4, p. 59 (ordered-pair definition) and Example 4.41, p. 72.
- P. J. Cameron, [*Notes on finite group theory*](https://webspace.maths.qmul.ac.uk/p.j.cameron/notes/gt.pdf), October 2013, §2.1.5, Proposition 2.1.8, p. 46 (on sets with more than one point).
- The mathlib Community, *mathlib4* at the pinned revision: [`MulAction.isPreprimitive_of_is_two_pretransitive`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/MultipleTransitivity.lean#L240 "MulAction.isPreprimitive_of_is_two_pretransitive").
