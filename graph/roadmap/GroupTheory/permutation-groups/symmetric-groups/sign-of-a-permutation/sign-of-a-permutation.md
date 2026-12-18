# Sign of a permutation of a finite set

Let $X$ be a finite set with $n$ elements, and let $\{\pm 1\}$ be the group of units of $\mathbb Z$. The *sign* is the group homomorphism $\operatorname{sign}\colon \operatorname{Sym}(X) \to \{\pm 1\}$ from the [symmetric group](../../../automorphisms/automorphism-groups/symmetric-group.md) of $X$ defined as follows. Number the elements of $X$ by a bijection $e\colon X \to \{0, 1, \dots, n - 1\}$. For a permutation $\sigma$ of $X$, an *inversion* of the permutation $\tau = e \sigma e^{-1}$ of $\{0, \dots, n - 1\}$ is a pair $i < j$ with $\tau(i) > \tau(j)$, and $\operatorname{sign}(\sigma) = (-1)^N$, where $N$ is the number of inversions of $\tau$. This value is the same for every numbering $e$. A permutation of sign $1$ is called *even*, one of sign $-1$ *odd*.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), https://www.jmilne.org/math/CourseNotes/GT.pdf, Chapter 4, p. 64 (inversions, even and odd permutations and the signature, for $X = \{1, \dots, n\}$), p. 65 (the signature is a homomorphism $S_n \to \{\pm 1\}$), and Remark 4.25, p. 66 (for a set $X$ with $n$ elements: the parity of the number of inversions does not depend on the ordering of $X$ chosen).
- Keith Conrad, *The sign of a permutation*, expository notes, <https://kconrad.math.uconn.edu/blurbs/grouptheory/sign.pdf>, §2, pp. 2–4, for the [description using transpositions](sign-of-a-product-of-transpositions.md) for $X = \{1, \dots, n\}$ with $n \ge 2$.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Equiv.Perm.sign`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Perm/Sign.lean#L357 "Equiv.Perm.sign"), in `Mathlib.GroupTheory.Perm.Sign`.
