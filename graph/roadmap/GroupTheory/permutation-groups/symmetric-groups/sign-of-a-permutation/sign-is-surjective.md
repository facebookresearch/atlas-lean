# The sign homomorphism of a finite set with at least two elements is surjective

Let $X$ be a finite set with at least two elements. Then the [sign](sign-of-a-permutation.md) $\operatorname{sign}\colon \operatorname{Sym}(X) \to \{\pm 1\}$ is surjective: some permutation of $X$ has sign $1$ and some permutation of $X$ has sign $-1$.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), https://www.jmilne.org/math/CourseNotes/GT.pdf, Chapter 4, p. 65, for $X = \{1, \dots, n\}$ with $n \ge 2$.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Equiv.Perm.sign_surjective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Perm/Sign.lean#L424 "Equiv.Perm.sign_surjective"), in `Mathlib.GroupTheory.Perm.Sign`.
