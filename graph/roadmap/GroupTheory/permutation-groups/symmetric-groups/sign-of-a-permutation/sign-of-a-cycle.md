# Sign of a cycle

Let $X$ be a finite set and let $f$ be a [cycle](../cycles-and-transpositions/cycle.md) of $X$ that moves exactly $r$ points. Then the [sign](sign-of-a-permutation.md) of $f$ is $-(-1)^r = (-1)^{r - 1}$.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), https://www.jmilne.org/math/CourseNotes/GT.pdf, Chapter 4, p. 67, after Corollary 4.27, for $X = \{1, \dots, n\}$: a cycle of length $r$ has signature $(-1)^{r-1}$.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Equiv.Perm.IsCycle.sign`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Perm/Cycle/Basic.lean#L432 "Equiv.Perm.IsCycle.sign"), in `Mathlib.GroupTheory.Perm.Cycle.Basic`.
